# syntax=docker/dockerfile:1.7
# Tuna SDK — Portable Container for macOS (Apple Silicon via Rosetta), Windows, and CI
# Platform: linux/amd64 (293 KB static Tree Calculus VM + self-hosted Tuna compiler)
#
# Quick start on macOS / Windows / Linux:
#   docker run --rm -it --platform linux/amd64 -v "$PWD:/work" -w /work ghcr.io/sroerick/tuna:latest tuna test
#   docker run --rm -it --platform linux/amd64 -v "$PWD:/work" -w /work ghcr.io/sroerick/tuna:latest sh

FROM alpine:3.21
LABEL org.opencontainers.image.title="Tuna SDK" \
      org.opencontainers.image.description="Self-hosted Tree Calculus functional language, proof kernel, Big-O perfer, and static x86-64 compiler" \
      org.opencontainers.image.url="https://tuna.town" \
      org.opencontainers.image.source="https://github.com/sroerick/tuna"

ARG TUNA_TARBALL=dist/tuna-v0.3.0-linux-x86_64.tar.gz

RUN apk add --no-cache bash ca-certificates coreutils curl git

COPY ${TUNA_TARBALL} /tmp/tuna.tar.gz
RUN mkdir -p /opt/tuna \
 && tar -xzf /tmp/tuna.tar.gz -C /opt/tuna --strip-components=1 \
 && rm -f /tmp/tuna.tar.gz \
 && chmod 0755 /opt/tuna/bin/tuna /opt/tuna/bin/tcvm \
 && ln -sf /opt/tuna/bin/tuna /usr/local/bin/tuna \
 && ln -sf /opt/tuna/bin/tcvm /usr/local/bin/tcvm \
 && chmod -R go-w /opt/tuna

ENV TUNA_HOME=/opt/tuna \
    PATH="/opt/tuna/bin:/usr/local/bin:/usr/bin:/bin"

WORKDIR /work

CMD ["sh", "-c", "echo 'Tuna SDK ready (TUNA_HOME=/opt/tuna). Try: tuna build /opt/tuna/examples/hello.tuna /tmp/hello && /tmp/hello world' && exec sh"]
