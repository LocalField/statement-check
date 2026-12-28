"""Run the calibration and compare it with the recorded verdicts.

    lake build                                  # once
    python3 calibrate.py run --workers 6        # every reference, one Lean process each
    python3 calibrate.py compare                # against results/*.jsonl
    python3 calibrate.py summary                # the table in the README

A check is limited by Lean's heartbeats (work done), not by time, so running in parallel does not change verdicts.
"""
import argparse, collections, json, os, pathlib, subprocess, sys, time
from concurrent.futures import ThreadPoolExecutor

HERE = pathlib.Path(__file__).resolve().parent
RUN = HERE / os.environ.get("CALIB_RUN", "run")
KEY = ("set", "ref", "cand", "level")
VAL = ("status", "verdict", "countermodel", "countermodel2", "valid", "result")
SKIP = {"begin", "done"}


def jobs():
    n = len(json.loads((HERE / "refs.json").read_text()))
    cfg = f'{json.dumps(str(RUN / "config.json"))}'
    out = [(part, f"{i:02d}", f"#calib_{cmd} {cfg} {i}") for part, cmd in (("check", "ref"), ("tests", "test"))
           for i in range(n)]
    return out + [("check", "swap", f"#calib_swap {cfg}"), ("check", "pb", f"#calib_pb {cfg}"),
                  ("tests", "syn", "#calib_syn")]


def one(job):
    part, tag, cmd = job
    out, src, ok = RUN / f"{part}_{tag}.jsonl", RUN / f"{part}_{tag}.lean", RUN / f"{part}_{tag}.ok"
    if ok.exists():
        return 0
    out.unlink(missing_ok=True)
    src.write_text("import Calibration.Generate\nset_option maxHeartbeats 0\n"
                   f"#statement_project CCM Compatibility\n{cmd}\n"
                   '#eval show IO Unit from StatementCheck.emit (Lean.Json.mkObj [("set", "done")])\n')
    lean = os.environ.get("CALIB_LEAN", "lake env lean").split()
    t = time.time()
    with (RUN / f"{part}_{tag}.log").open("w") as log:
        rc = subprocess.run(lean + [str(src)], cwd=HERE, stdout=log, stderr=log,
                            env={**os.environ, "STATEMENT_CHECK_OUT": str(out)}).returncode
    # a tactic can log an error without stopping the job, so completion is the final `done` row, not the exit code
    last = out.read_text().splitlines()[-1:] if out.exists() else []
    finished = bool(last) and json.loads(last[0])["set"] == "done"
    if finished:
        ok.touch()
    note = "" if finished else "  INCOMPLETE" if rc == 0 else f"  INCOMPLETE (exit {rc})"
    print(f"{part}_{tag} {time.time() - t:.0f}s{note}{' (logged an error)' if finished and rc else ''}", flush=True)
    return 0 if finished else 1


def run(workers):
    RUN.mkdir(exist_ok=True)
    (RUN / "config.json").write_text(json.dumps({"mode": "tests", "refs": "refs.json"}))
    with ThreadPoolExecutor(workers) as ex:
        bad = sum(rc != 0 for rc in ex.map(one, jobs()))
    print("incomplete jobs:", bad)
    return bad != 0


def rows(paths):
    out = collections.defaultdict(list)
    for p in paths:
        for line in p.read_text().splitlines():
            d = json.loads(line)
            if d["set"] not in SKIP:
                out[tuple(str(d.get(k, "")) for k in KEY)].append(tuple(str(d.get(k, "")) for k in VAL))
    return {k: sorted(v) for k, v in out.items()}


def compare():
    bad = 0
    for part in ("check", "tests"):
        old = rows([HERE / "results" / f"{part}.jsonl"])
        new = rows(sorted(RUN.glob(f"{part}_*.jsonl")))
        diff = [k for k in old.keys() | new.keys() if old.get(k) != new.get(k)]
        print(f"{part}: {sum(map(len, old.values()))} recorded rows, {sum(map(len, new.values()))} new, "
              f"{len(diff)} keys differ")
        for k in sorted(diff)[:60]:
            print("  ", k, "\n      recorded", old.get(k), "\n      new     ", new.get(k))
        bad += len(diff)
    return bad != 0


def summary():
    for part in ("check", "tests"):
        c = collections.Counter()
        for line in (HERE / "results" / f"{part}.jsonl").read_text().splitlines():
            d = json.loads(line)
            if "status" in d and d["set"] not in SKIP:
                c[(d["set"], d.get("verdict") or d["status"])] += 1
        for k in sorted(c):
            print(part, *k, c[k])


if __name__ == "__main__":
    ap = argparse.ArgumentParser()
    ap.add_argument("cmd", choices=["run", "compare", "summary"])
    ap.add_argument("--workers", type=int, default=4)
    a = ap.parse_args()
    sys.exit({"run": lambda: run(a.workers), "compare": compare, "summary": summary}[a.cmd]())
