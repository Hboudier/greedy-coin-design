"""Freshly check the axiom dependencies of the general manuscript claims."""
from pathlib import Path
import re
import subprocess
import sys

ALLOWED = {"propext", "Quot.sound", "Classical.choice"}


def expected_declarations(project: Path) -> set[str]:
    manifest = [
        line.strip()
        for line in (project / "core_claims.txt").read_text(encoding="utf-8").splitlines()
        if line.strip() and not line.startswith("#")
    ]
    listed = re.findall(r"^#print axioms (\S+)", (project / "CoinProof.lean").read_text(
        encoding="utf-8"
    ), re.M)
    if not manifest or len(manifest) != len(set(manifest)) or len(listed) != len(set(listed)):
        raise ValueError("Missing or duplicate core claim declarations")
    if set(manifest) != set(listed):
        raise ValueError(
            f"Core claim manifest disagrees with entry point: missing {set(manifest)-set(listed)}, "
            f"unregistered {set(listed)-set(manifest)}"
        )
    public = {
        "Coins." + name
        for path in (project / "CoinProof").rglob("*.lean")
        for name in re.findall(r"^(?:theorem|lemma) (\S+)", path.read_text(encoding="utf-8"), re.M)
    }
    if public != set(manifest):
        raise ValueError(f"Core public theorem coverage mismatch: {public ^ set(manifest)}")
    return set(manifest)


def verify_output(output: str, expected: set[str]) -> None:
    dependencies = dict(re.findall(r"'([^']+)' depends on axioms: \[([^]]*)\]", output))
    axiom_free = set(re.findall(r"'([^']+)' does not depend on any axioms", output))
    missing = expected - dependencies.keys() - axiom_free
    unsupported = {
        name: {axiom.strip() for axiom in listing.split(",") if axiom.strip()} - ALLOWED
        for name, listing in dependencies.items()
        if name in expected
    }
    unsupported = {name: axioms for name, axioms in unsupported.items() if axioms}
    if missing or unsupported:
        raise ValueError(f"Axiom audit failed. Missing declarations {missing}. Unexpected axioms {unsupported}.")
    if re.search(r"declaration uses ['’]sorry['’]", output):
        raise ValueError("Lean reported a sorry placeholder")


def run(project: Path, args: list[str]) -> str:
    result = subprocess.run(args, cwd=project, capture_output=True, encoding="utf-8",
                            errors="replace", check=False)
    print(result.stdout, end="")
    print(result.stderr, end="", file=sys.stderr)
    result.check_returncode()
    output = result.stdout + result.stderr
    if re.search(r"declaration uses ['’]sorry['’]", output):
        raise ValueError("Lean reported a sorry placeholder")
    return output


def main() -> None:
    project = Path(__file__).resolve().parent
    expected = expected_declarations(project)
    run(project, ["lake", "build"])
    # Do not accept cached audit logs as evidence: run the current entry point again.
    output = run(project, ["lake", "env", "lean", "CoinProof.lean"])
    verify_output(output, expected)
    print(f"Checked {len(expected)} general declarations.")


if __name__ == "__main__":
    main()
