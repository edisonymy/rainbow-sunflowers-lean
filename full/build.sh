#!/usr/bin/env bash
# Compile the modules listed in a plan file:  build.sh PLAN MINUTES
# A module that runs out of memory is tried again with less running beside it.
# Failures do not stop the job: what is compiled is kept, the next wave plans the rest.
set -uo pipefail
deadline=$((SECONDS + 60 * $2))

# Compressed swap in memory, then a swap file.
if sudo modprobe zram && dev=$(sudo zramctl --find --size 24G --algorithm zstd); then
  sudo mkswap "$dev" >/dev/null && sudo swapon --priority 100 "$dev"
fi
if sudo fallocate -l 12G /mnt/full.swap; then
  sudo chmod 600 /mnt/full.swap
  sudo mkswap /mnt/full.swap >/dev/null && sudo swapon /mnt/full.swap
fi
free -h; df -h . /mnt

build() {   # build THREADS KIND
  mapfile -t targets < <(awk -v kind="$2" 'kind == "all" || $1 == kind { print "+" $2 ":olean" }' "$plan")
  local left=$((deadline - SECONDS))
  if (( ${#targets[@]} == 0 || left < 60 )); then return 0; fi
  echo "::group::${#targets[@]} modules ($2), $1 at a time, $((left / 60)) minutes left"
  # The memory limit makes the kernel stop one Lean process instead of the whole machine.
  sudo systemd-run --scope --quiet --uid="$(id -u)" --gid="$(id -g)" \
    -p MemoryMax=88% -p OOMPolicy=continue \
    env HOME="$HOME" PATH="$PATH" LEAN_NUM_THREADS="$1" \
    timeout --kill-after=30s "$left" lake build "${targets[@]}"
  local status=$?
  echo "::endgroup::"
  echo "exit status $status"
  return $status
}

plan=$1
build 4 light || build 2 light
build 2 all || build 1 all
sudo dmesg | grep -i 'out of memory' | tail -n 20
exit 0
