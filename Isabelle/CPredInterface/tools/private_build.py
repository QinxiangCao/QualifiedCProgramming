"""Strict Isabelle2025-2 builds with shared preparation and private check outputs."""
import argparse
from contextlib import contextmanager
import json
import math
import os
import shutil
from pathlib import Path
import subprocess
import sys
import tempfile
import time
import uuid

ROOT = Path(__file__).resolve().parents[3]
sys.path.insert(0, str(ROOT / '.agents/scripts/vc-proving'))
from isabelle_backend.build_resources import contained, permit
from isabelle_backend.process import run_contained_process, ContainmentError


def path_string(path):
    value = Path(path).resolve().as_posix()
    return '/cygdrive/' + value[0].lower() + '/' + value[3:] if os.name == 'nt' else value


def scala_list(values):
    return 'List(' + ','.join(json.dumps(str(v), ensure_ascii=True) for v in values) + ')'


def scala_code(*, dirs, session, private, mode, options):
    """No interpolated Isar or Scala supplied by a generated package."""
    opts = ''.join(' + ' + json.dumps(value) for value in options)
    code = '''
      val thread = isabelle.Isabelle_Thread.fork(name="qcp-build") { try {
        val options = isabelle.Options.init() OPTIONS;
        require(!options.bool("build_database") && !options.bool("build_database_server") &&
          !options.bool("system_heaps") && options.string("build_engine").isEmpty,
          "QCP isolated checks require local user heaps and the default build engine");
        val dirs = DIRS.map(isabelle.Path.explode);
        val target = TARGET;
        val privatePath = PRIVATE;
        def build(requirements: Boolean, dry: Boolean, shared: Boolean, heap: Boolean=false) =
          isabelle.Build.build(options,
            private_dir=if(shared) None else Some(isabelle.Path.explode(privatePath)),
            selection=isabelle.Sessions.Selection(requirements=requirements, sessions=List(target)),
            dirs=dirs, no_build=dry, build_heap=shared || requirements || heap, max_jobs=Some(1),
            progress=new isabelle.Console_Progress(verbose=true),
            session_setup=(name, _) => if(!shared && name != target)
              isabelle.error("QCP_PARENT_CHANGED: " + name));
        def guarded_build(): isabelle.Build.Results = {
          val progress = new isabelle.Console_Progress(verbose=true);
          val engine = new isabelle.Build.Engine("") {
            override def open_build_process(ctx: isabelle.Build.Context,
              p: isabelle.Progress, s: isabelle.SSH.Server): isabelle.Build_Process =
              new isabelle.Build_Process(ctx, p, s) {
                override protected def start_session(state: isabelle.Build_Process.State,
                  name: String, ancestors: List[isabelle.Build_Process.Result]): isabelle.Build_Process.State = {
                  if(name != target) {
                    val save = build_context.store_heap || state.sessions.store_heap(name);
                    val (current, _) = store.check_output(_database_server, name,
                      sources_shasum=state.sessions(name).sources_shasum,
                      input_shasum=store.make_shasum(ancestors.map(_.output_shasum)),
                      build_thorough=build_context.sessions_structure(name).build_thorough,
                      fresh_build=build_context.fresh_build, store_heap=save);
                    if(!current || !ancestors.forall(_.current))
                      isabelle.error("QCP_PARENT_CHANGED_BEFORE_JOB: " + name);
                  } else {
                    val publicDirs = store.clean_dirs.filterNot(_ == store.output_dir);
                    val files = List(isabelle.Store.heap(name), isabelle.Store.log_db(name),
                      isabelle.Store.log(name), isabelle.Store.log_gz(name));
                    if(publicDirs.exists(dir => files.exists(file => (dir + file).is_file)))
                      isabelle.error("QCP_PRIVATE_SESSION_NAME_COLLISION: " + name);
                  };
                  super.start_session(state, name, ancestors)
                }
              }
          };
          val privateStore = engine.build_store(options, private_dir=Some(isabelle.Path.explode(privatePath)));
          isabelle.using(privateStore.open_server()) { server =>
            val selection = isabelle.Sessions.Selection(sessions=List(target));
            val full = isabelle.Sessions.load_structure(privateStore.options, dirs=dirs);
            val deps = isabelle.Sessions.deps(full.selection(selection), progress=progress,
              inlined_files=true).check_errors;
            val ctx = isabelle.Build.Context(privateStore, deps, engine=engine,
              hostname=isabelle.Build.hostname(privateStore.options), jobs=1, master=true);
            val result = engine.run_build_process(ctx, progress, server);
            if(result.unfinished.nonEmpty) progress.echo("Unfinished session(s): " + result.unfinished.mkString(", "));
            result
          }
        };
        MODE
      } catch { case ex: Throwable => ex.printStackTrace(); sys.exit(1) } };
      thread.join();
    '''
    actions = {
        'private': '''val ready = build(true, true, false);
          if(!ready.ok) { println("QCP_PARENT_CHANGED"); sys.exit(75) };
          val checked = guarded_build();
          if(!build(true, true, false).ok) {
            println("QCP_PARENT_CHANGED_DURING_CHECK"); sys.exit(76) };
          sys.exit(checked.rc);''',
        'ready-shared': 'sys.exit(if(build(false, true, false, true).ok) 0 else 75);',
        'prepare': 'sys.exit(build(true, false, true).rc);',
        'shared': 'sys.exit(build(false, false, true).rc);',
    }
    # Replace whole tokens only; inserted strings are never processed again.
    import re
    replacements = {'OPTIONS': opts, 'DIRS': scala_list(dirs), 'TARGET': json.dumps(session),
                    'PRIVATE': json.dumps(path_string(private)), 'MODE': actions[mode]}
    code = re.sub(r'\b(?:OPTIONS|DIRS|TARGET|PRIVATE|MODE)\b', lambda m: replacements[m[0]], code)
    return '{ ' + ' '.join(line.strip() for line in code.splitlines()) + ' }'


def identity(command, timeout):
    expression = ('println("QCP_BUILD_STORE=" + isabelle.JSON.Format(List('
        'isabelle.Isabelle_System.getenv("ISABELLE_IDENTIFIER"), '
        'isabelle.ML_Settings.init().ml_identifier, '
        'new java.io.File(isabelle.File.platform_path(isabelle.Path.explode("$ISABELLE_HEAPS").expand)).getCanonicalPath, '
        'new java.io.File(isabelle.File.platform_path(isabelle.Path.explode("$ISABELLE_HEAPS_SYSTEM").expand)).getCanonicalPath)))')
    result = run_contained_process(command + ['scala', '-e', expression], cwd=ROOT,
                                   timeout_seconds=timeout)
    records = [s.partition('=')[2] for s in result.stdout.splitlines() if s.startswith('QCP_BUILD_STORE=')]
    if result.returncode or result.cleanup_incomplete or len(records) != 1:
        raise ContainmentError('Cannot determine Isabelle heap stores: ' + result.stderr[-2000:])
    values = json.loads(records[0])
    if len(values) != 4 or not all(isinstance(v, str) and v for v in values):
        raise ValueError('Invalid Isabelle heap-store identity')
    if values[0] != 'Isabelle2025-2':
        raise ValueError('Private checks require Isabelle2025-2, got ' + values[0])
    # The identifier is installation-specific; storage coordination must also
    # cover another installation using the same on-disk heaps.
    return dict(ml=values[1], user=os.path.normcase(values[2]), system=os.path.normcase(values[3]))


def run(command, *, dirs, session, output, timeout=1800, shared=False, options=()):
    from isabelle_backend.locks import file_mutex, safe_path
    output = safe_path(output)
    output.mkdir(parents=True, exist_ok=True)
    with file_mutex(output / 'owner.lock'):
        return _run(command, dirs=dirs, session=session, output=output,
                    timeout=timeout, shared=shared, options=options)


@contextmanager
def audit_directory(*, prefix, dir=None):
    directory = tempfile.mkdtemp(prefix=prefix, dir=dir)
    try:
        yield directory
    except BaseException as error:
        if (isinstance(error, (ContainmentError, KeyboardInterrupt, SystemExit))
                or getattr(error, 'cleanup_incomplete', False)):
            print('Isabelle audit retained for cleanup investigation: ' + directory, file=sys.stderr)
        else:
            shutil.rmtree(directory)
        raise
    else:
        shutil.rmtree(directory)


def _run(command, *, dirs, session, output, timeout=1800, shared=False, options=()):
    if not math.isfinite(timeout) or timeout <= 0:
        raise ValueError('Isabelle execution timeout must be finite and positive')
    output = Path(output)
    output.mkdir(parents=True, exist_ok=True)
    queue_budget = float(os.environ.get('QCP_ISABELLE_QUEUE_TIMEOUT_SECONDS', '1800'))
    if not math.isfinite(queue_budget) or queue_budget <= 0:
        raise ValueError('Isabelle queue timeout must be finite and positive')
    startup = time.monotonic()
    store = identity(command, min(timeout, 120))
    private_output = output / ('session-' + uuid.uuid4().hex)
    timing = dict(queue_seconds=0.0, preparation_seconds=0.0, execution_seconds=0.0,
                  cleanup_validation_seconds=0.0, exclusive_preparation_seconds=0.0,
                  startup_seconds=time.monotonic() - startup,
                  output=str(private_output.resolve()), session=session, store=store, phase='queue')
    started = time.monotonic()
    queue_deadline = started + queue_budget
    execution_remaining = float(timeout)
    logs = []
    strict_options = ['threads=1', 'quick_and_dirty=false', 'parallel_proofs=0',
                      'timeout=' + str(timeout), *options]
    if any(value.startswith(('quick_and_dirty=', 'threads=', 'parallel_proofs='))
           and value not in ('quick_and_dirty=false', 'threads=1', 'parallel_proofs=0') for value in options):
        raise ValueError('Unsupported isolated build option')

    def invoke(scope, mode):
        nonlocal execution_remaining
        if execution_remaining <= 0:
            raise TimeoutError('Isabelle execution budget exhausted')
        code = scala_code(dirs=dirs, session=session, private=private_output, mode=mode, options=strict_options)
        timing['phase'] = 'preparation' if mode in ('prepare', 'shared', 'ready-shared') else 'execution'
        begin = time.monotonic()
        result = contained(command + ['scala', '-e', code], cwd=ROOT, timeout=execution_remaining, scope=scope,
                           queue_timeout=max(0, queue_budget - timing['queue_seconds']))
        elapsed = time.monotonic() - begin
        registration_queue = result.containment.get('registration_queue_seconds', 0.0)
        cleanup_validation = result.containment.get('cleanup_validation_seconds', 0.0)
        execution_remaining -= elapsed - registration_queue
        timing['queue_seconds'] += registration_queue
        timing['preparation_seconds'] += cleanup_validation
        timing['cleanup_validation_seconds'] += cleanup_validation
        if mode in ('prepare', 'shared'):
            timing['exclusive_preparation_seconds'] += max(0, elapsed - registration_queue - cleanup_validation)
        timing['preparation_seconds' if mode in ('prepare', 'shared', 'ready-shared') else 'execution_seconds'] += max(0, elapsed - registration_queue - cleanup_validation)
        logs.append(result.stdout + result.stderr)
        if result.cleanup_incomplete:
            raise ContainmentError('Private build cleanup unconfirmed; its permit remains blocked by the process record')
        timing['returncode'] = result.returncode
        return result

    def lease(write):
        remaining = queue_deadline - time.monotonic() + timing['preparation_seconds'] + timing['execution_seconds']
        return permit(store, write=write, output=private_output, timeout=max(0, remaining))

    def completed(result):
        timing['outcome'] = ('passed' if result.returncode == 0 else
                             'execution-timeout' if result.returncode == 124 else 'check-failed')
        timing['phase'] = 'complete'
        return subprocess.CompletedProcess(command, result.returncode, ''.join(logs), '')

    try:
        # Test readiness under a reader. Only a stale dependency graph requests
        # a writer; another waiter may have completed the update in the meantime.
        for _ in range(3):
            timing['phase'] = 'queue'
            queued = time.monotonic()
            with lease(False) as scope:
                timing['queue_seconds'] += time.monotonic() - queued
                result = invoke(scope, 'ready-shared' if shared else 'private')
                if result.returncode != 75:
                    return completed(result)
            timing['phase'] = 'queue'
            queued = time.monotonic()
            with lease(True) as scope:
                timing['queue_seconds'] += time.monotonic() - queued
                result = invoke(scope, 'shared' if shared else 'prepare')
                if result.returncode or shared:
                    return completed(result)
        raise ValueError('Parent dependencies repeatedly changed; retry after input stabilization')
    except BaseException as error:
        if timing['phase'] == 'queue':
            timing['queue_seconds'] += time.monotonic() - queued
        timing['outcome'] = ('queue-timeout' if isinstance(error, TimeoutError) and timing['phase'] == 'queue'
                             else 'cleanup-unconfirmed' if isinstance(error, ContainmentError) else 'tool-error')
        timing['error'] = str(error)
        raise
    finally:
        timing['total_seconds'] = time.monotonic() - startup
        (output / 'runtime.json').write_text(json.dumps(timing, indent=2) + '\n', encoding='utf-8')
        (output / 'build.log').write_text(''.join(logs), encoding='utf-8')


def run_build(argv, *, output, timeout=1800, shared=False, stdout=None, stderr=None):
    """Accept only the build options emitted by the two Isabelle check tools."""
    index = argv.index('build')
    command, arguments = argv[:index], argv[index + 1:]
    dirs, options, sessions = [], [], []
    it = iter(arguments)
    for arg in it:
        if arg == '-d': dirs.append(next(it))
        elif arg == '-o': options.append(next(it))
        elif arg in ('-v', '-b'): pass
        elif arg.startswith('-'): raise ValueError('Unsupported isolated build argument: ' + arg)
        else: sessions.append(arg)
    if len(sessions) != 1:
        raise ValueError('Private build requires exactly one selected session')
    try:
        result = run(command, dirs=dirs, session=sessions[0], output=output, timeout=timeout,
                     shared=shared, options=options)
    except TimeoutError as error:
        result = subprocess.CompletedProcess(command, 124, str(error) + '\n', '')
    if stdout is not None: stdout.write(result.stdout)
    else: print(result.stdout, end='')
    return result


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--output', type=Path, required=True)
    parser.add_argument('--timeout', type=float, default=1800)
    parser.add_argument('command', nargs=argparse.REMAINDER)
    args = parser.parse_args()
    raise SystemExit(run_build(args.command, output=args.output, timeout=args.timeout).returncode)
