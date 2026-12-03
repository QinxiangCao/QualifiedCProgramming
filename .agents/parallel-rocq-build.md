# Parallel Rocq proof builds

Keep `.parallel/cache` and the worker worktrees under the same sandbox root for Dune's hardlink cache to work. Use Dune's default `_build` directory in each worktree.

## Create a worker worktree

From the main worktree, repeat with `agent2`, `agent3`, etc. as needed:

```sh
mkdir -p .parallel/cache

git worktree add --detach --no-checkout .parallel/agent1 HEAD
git ls-files -z | xargs -0 -r -n 128 cp -a --parents --reflink=always --target-directory=.parallel/agent1
git -C .parallel/agent1 reset --mixed -q HEAD
```

Assign distinct proof files to each worker.

## Build

First, build the shared dependencies from the main worktree with `-j4`:

```sh
env DUNE_CACHE_ROOT="$PWD/.parallel/cache" dune build --root . Rocq/Verification/VCPrelude.vo -j4
```

Then each agent builds its assigned proof target with `-j1`:

```sh
cd .parallel/agent1
env DUNE_CACHE_ROOT="$PWD/../cache" dune build --root . Rocq/path/to/target_goal_check.vo -j1
```
