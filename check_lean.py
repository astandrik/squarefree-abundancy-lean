"""Run from a Lake environment. Reject missing reports or unexpected axiom dependencies."""
from pathlib import Path
import re
import subprocess
import sys


AUDITS = ("Audit", "AuditFibers", "AuditAllFibers", "AuditDenominators")
EXPECTED = set("""
basis value_coords coords_value image_iff recover_some_iff recover_none_iff
injective_squarefree largest_dvd_den denominator_bound
denominator_recurrence den_eq_prime_iff below_of_dvd_succ prime_denominator_iff
small_prime_iff strip_iff mem_collect_iff mem_primeFiber_iff
D_formula D_idempotent range_iff admissible_iff range_iff_odd_or_two below_iff
mem_sqDivs peel_iff next_lt mem_fiber_iff fiber_nonempty_iff fiber_prime
fiber_prime_iff branch_unique fiber_step card_step fiberCount_eq
shared_den large_prime_fibers unbounded_count
""".split())
AXIOMS = {"propext", "Classical.choice", "Quot.sound"}


def main():
    seen = set()
    examples = 0
    reductions = 0
    for module in AUDITS:
        path = Path(__file__).resolve().with_name(module + ".lean")
        source = path.read_text(encoding="utf-8")
        examples += len(re.findall(r"^example\b", source, flags=re.MULTILINE))
        reductions += source.count("by decide +kernel")
        result = subprocess.run(["lean", "-DwarningAsError=true", path.name],
                                cwd=path.parent, text=True, stdout=subprocess.PIPE,
                                stderr=subprocess.STDOUT)
        sys.stdout.write(result.stdout)
        result.check_returncode()
        reports = re.findall(r"'Abundancy\.(\w+)' depends on axioms:\s*\[([^\]]*)\]",
                             result.stdout)
        for name, listing in reports:
            used = {ax.strip() for ax in listing.split(",")}
            if name in seen or used != AXIOMS:
                raise ValueError(f"{name}: duplicate or unexpected axioms {used}")
            seen.add(name)
    if seen != EXPECTED:
        raise ValueError(f"mismatched theorem names: {seen ^ EXPECTED}")
    if reductions != 30 or examples - reductions != len(EXPECTED):
        raise ValueError("unexpected number of typed checks or kernel examples")
    print(f"PASS: {len(seen)} literal contracts and axiom lists, {reductions} kernel examples")


if __name__ == "__main__":
    main()
