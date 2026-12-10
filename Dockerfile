FROM debian:bookworm-slim

RUN apt-get update \
    && apt-get install -y --no-install-recommends \
       build-essential ca-certificates curl libgmp-dev opam pkg-config python3 \
    && rm -rf /var/lib/apt/lists/* \
    && useradd --create-home --shell /bin/bash coq

USER coq
WORKDIR /home/coq/qcp

# Resolve the same minimal Rocq toolchain as the native opam setup.
# Docker already isolates package builds, so opam does not need bubblewrap.
ARG MAKE_JOBS=4
ENV OPAMJOBS=${MAKE_JOBS}
RUN opam init --bare --disable-sandboxing --no-setup -y \
    && opam switch create rocq-9.1.0 \
       --packages=ocaml-base-compiler.4.14.2,rocq-core.9.1.0,rocq-stdlib.9.0.0,dune.3.21.0 \
       -y \
    && opam clean -ay
ENV PATH="/home/coq/.opam/rocq-9.1.0/bin:${PATH}"

COPY --chown=coq:coq . .
USER root
# COPY sets ownership of the contents; WORKDIR may already belong to root.
RUN chown coq:coq . && chmod -R u+w . \
    && if [ -f bin/linux/symexec ]; then chmod +x bin/linux/*; fi
USER coq

# Build the core theories with the Rocq-native Dune rules.
RUN DUNE_CACHE_ROOT="$PWD/.parallel/cache" dune build --root . -j"${MAKE_JOBS}" \
    @Rocq/Common/all @Rocq/CoreLang/all @Rocq/GraphLib/all @Rocq/MaxMinLib/all \
    @Rocq/MonadLib/all @Rocq/SeparationLogic/all @Rocq/StrategyLib/all \
    @Rocq/SumLib/all @Rocq/Verification/all @Rocq/algorithms/all \
    @Rocq/auxlibs/all @Rocq/compcert_lib/all @Rocq/fixedpoints/all \
    @Rocq/flocq/all @Rocq/listlib/all @Rocq/sets/all @Rocq/stdlib/all \
    @Rocq/tracelib/all @Rocq/unifysl/all Rocq/coq-record-update/src/RecordUpdate.vo

CMD ["/bin/bash"]
