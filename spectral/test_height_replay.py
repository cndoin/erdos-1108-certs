"""Test interrupted Lean build detection and the external axiom report parser."""
from contextlib import redirect_stdout
from io import StringIO
from pathlib import Path
from tempfile import TemporaryDirectory

from height_replay import TARGETS, artifacts_ready, audit


def check(claim):
    if not claim:
        raise ArithmeticError("height replay control failed")


def test():
    with TemporaryDirectory() as root:
        target = Path(root) / "Example.olean"
        paths = [target.with_suffix(s) for s in
                 (".olean", ".olean.private", ".olean.server", ".ir", ".ir.sig")]
        for p in paths:
            p.write_bytes(b"olean\x02example")
        check(artifacts_ready(target))
        for p in paths:
            p.unlink()
            check(not artifacts_ready(target))
            for content in (b"", b"\0" * 176, b"olean\x01"):
                p.write_bytes(content)
                check(not artifacts_ready(target))
            p.write_bytes(b"olean\x02example")
            check(artifacts_ready(target))

    rows = [f"'{key}' depends on axioms: [propext, Classical.choice, Quot.sound]"
            for key in TARGETS.values()]
    report = "\n".join(rows)
    with redirect_stdout(StringIO()):
        audit(report)
        for bad in (rows[0], rows[1], report + "\n" + rows[0],
                    report.replace("propext", "sorryAx"),
                    report.replace("Quot.sound", "Quot.sound, extra")):
            try:
                audit(bad)
            except ValueError:
                continue
            raise ArithmeticError("bad axiom report accepted")
    with redirect_stdout(StringIO()):
        audit(Path(__file__).with_name("height-axioms.txt").read_text(encoding="utf8"))
    print("height replay controls passed")


if __name__ == "__main__":
    test()
