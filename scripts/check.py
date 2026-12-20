#!/usr/bin/env python3
"""Build and replay the public TR0 entry point; audit the actual theorem types."""

import argparse
from pathlib import Path
import re
import subprocess

ROOT = Path(__file__).resolve().parents[1]
THEOREMS = """
Z2BMS.Matrix.expose
Z2BMS.Matrix.rank_eq_iSup_succ
Z2BMS.Matrix.fork_all
TR0.Five.path
TR0.Five.generated
TR0.Five.expansion
TR0.Five.parents
TR0.Five.cut_raw
TR0.Five.child_raw
TR0.Five.strict
TR0.Five.exact_sup
TR0.Five.lower_iff
TR0.Five.between_ca
TR0.Five.below_sso
TR0.Five.sso_lt_later
TR0.Five.cuts_strict
TR0.Five.cuts_cofinal
TR0.scheme_iff
TR0.models_iff
TR0.full_models
TR0.ca_of_recursion
TR0.Glue.solve
TR0.closure_of_z2
TR0.z2_models_tr
TR0.Upper.initial
TR0.Upper.high_refresh
Z2BMS.Logic.norm_z2
Z2BMS.Logic.derive
TR0.models_ca
TR0.caToTR
TR0.trToZ2
TR0.ca_le_pto
TR0.pto_le_z2
TR0.pto_cofinal
TR0.calibration_iff
TR0.Upper.Seal.excludes_keys
TR0.Upper.settle
TR0.Upper.Rules.eval_unique
TR0.Upper.Rules.persistent
TR0.Upper.Pool.demand
TR0.Upper.Pool.challenge_generic_wellOrder
TR0.Upper.Pool.minimum_generic
TR0.LowerBound.lower_of_stops
TR0.LowerBound.lower_of_guarded_stops
TR0.LowerBound.exists_primitive_of_stops
Z2BMS.Logic.compile_prefix
TR0.Inline.read_step
TR0.Inline.depth_step
TR0.Inline.read_full
TR0.Inline.read_part
TR0.Inline.read_negBit
TR0.Upper.Universe.closed_generic
TR0.Upper.Universe.model_extensionality
TR0.Upper.Universe.comparison_generic
TR0.Upper.Universe.sentence_generic
TR0.Upper.Pool.fresh
TR0.Upper.Pool.nand_generic
TR0.Upper.Pool.negNum_generic
TR0.Upper.Pool.negBlock_generic
TR0.Upper.Pool.truth_generic
TR0.Upper.base_generic
TR0.Upper.refute_generic
TR0.Upper.upper_of_models
TR0.LowerBound.depthConsistent_generated
TR0.LowerBound.simulate
TR0.LowerBound.render_cut_child
TR0.Upper.gateCA_generic
TR0.Upper.ca_models_generic
TR0.Upper.Pool.gap_generic
TR0.Upper.pair_read_generic
TR0.Upper.Pool.early_generic
TR0.Upper.missing_read_generic
TR0.Upper.prepare_window
TR0.Upper.refill
TR0.Upper.choose_outcome
TR0.Upper.outcome_generic
TR0.Inline.exclusion_sol
TR0.Inline.solution_of_full
TR0.Upper.no_split_generic
TR0.Upper.no_raw_generic
TR0.Upper.theory_of_complete
TR0.Upper.complete_generic
TR0.Upper.models_generic
TR0.Upper.refute_challenge
TR0.Upper.presentation_lt_cut
TR0.Upper.upperBound
TR0.Upper.pto_le_cut
TR0.pto_lt_next_ca
TR0.pto_strict_pos
TR0.pto_lt_z2
TR0.pto_one_lt_sso
TR0.sso_lt_later
TR0.calibration_iff_lower
TR0.LowerBound.lower_of_closed
TR0.LowerBound.sharpAction_standard
TR0.LowerBound.lower_of_sharp
TR0.LowerBound.lookupOp_univ
TR0.LowerBound.exists_lookup_table_complement
TR0.LowerBound.recover_model
TR0.LowerBound.exists_first_sequence_with_table
TR0.LowerBound.first_access
TR0.LowerBound.exists_trace
TR0.LowerBound.output_eq_recover
TR0.LowerBound.all_traces
TR0.LowerBound.rich_traces
TR0.LowerBound.rich_prefix
TR0.LowerBound.merged_saturates
TR0.LowerBound.Chain.owns_earlier
TR0.LowerBound.first_chain
TR0.independent_of_above
TR0.cut_threshold
TR0.five_threshold
TR0.LowerBound.Chain.owns_anchor
TR0.LowerBound.Chain.anchor_iff
TR0.LowerBound.Chain.anchor_correct
TR0.LowerBound.Chain.anchor_stage_tests_agree
TR0.LowerBound.first_chain_with_anchors
TR0.LowerBound.sharp_rules
TR0.LowerBound.openStepCode_std
TR0.LowerBound.sharp_effective
TR0.LowerBound.sharp_protect
TR0.LowerBound.sharp_zero
TR0.LowerBound.absolute_iff
TR0.LowerBound.transfer_W
TR0.LowerBound.stitch_inductive
TR0.LowerBound.stitch
TR0.LowerBound.permit_down
TR0.LowerBound.route_coded
TR0.LowerBound.route_cascade
TR0.LowerBound.gears
TR0.LowerBound.vectorsGuard
TR0.LowerBound.raiseText_branches
TR0.LowerBound.lower_step
TR0.LowerBound.lower_slot
TR0.LowerBound.restrictGuard
TR0.LowerBound.Packet.transport
TR0.Order.WO.toInternal
TR0.Order.tapes
TR0.Order.treeGuard
TR0.Order.kb_linear
TR0.Order.good_of_children
TR0.Order.natWO
TR0.Order.run_present
TR0.Order.ticket_large
TR0.Order.cascade_coded
TR0.Order.reached_cascade
TR0.Order.history_wo
TR0.Order.history_fresh
TR0.Order.history_cofinal
TR0.LowerBound.first_tower
TR0.LowerBound.tower_of_chain
TR0.LowerBound.collar_step
TR0.LowerBound.skip_step
TR0.LowerBound.Support.initial
TR0.LowerBound.Support.weaken
TR0.LowerBound.Support.unpack
TR0.LowerBound.support_coded
TR0.LowerBound.project_call
TR0.LowerBound.support_update
TR0.LowerBound.collarGuard
TR0.LowerBound.Packet.replicate
TR0.LowerBound.batchGuard
TR0.LowerBound.tail_inductive
TR0.LowerBound.tail_appends
TR0.LowerBound.active_move
TR0.LowerBound.busy
TR0.LowerBound.raise_context
TR0.LowerBound.trial_induct
TR0.LowerBound.recurrenceGuard
TR0.LowerBound.kits
TR0.LowerBound.trial_x
TR0.LowerBound.trial_z
TR0.LowerBound.empty_x
TR0.LowerBound.empty_z
TR0.LowerBound.base_of_smaller
TR0.LowerBound.descent
TR0.LowerBound.descent_root
TR0.LowerBound.first_supply
TR0.LowerBound.stem_guard_sharp
TR0.LowerBound.safe_succ
TR0.LowerBound.main_lemma
TR0.LowerBound.safe_all
TR0.LowerBound.root_closed
TR0.LowerBound.lower_of_supply
TR0.LowerBound.first_supplied
TR0.LowerBound.first_lower
TR0.pi11_tr0_eq_cut
TR0.ca_one_lt_tr_one
""".split()
ALLOWED = {"propext", "Classical.choice", "Quot.sound"}


def run(*args, **kwargs):
    return subprocess.run(args, cwd=ROOT, check=True, **kwargs)


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("--quick", action="store_true", help="skip fresh kernel replay")
    args = parser.parse_args()
    run("lake", "--wfail", "build")
    lines = ["import TR0"]
    for name in THEOREMS:
        lines.extend([f"#check {name}", f"#print axioms {name}"])
    result = run("lake", "env", "lean", "--stdin", input="\n".join(lines) + "\n",
                 encoding="utf8", stdout=subprocess.PIPE)
    print(result.stdout, end="")
    for name in THEOREMS:
        match = re.search(
            rf"'{re.escape(name)}' (?:does not depend on any axioms|depends on axioms: \[([^\]]*)\])",
            result.stdout,
        )
        if match is None:
            raise SystemExit(f"Missing axiom report: {name}")
        used = set((match.group(1) or "").split(", ")) - {""}
        if not used <= ALLOWED:
            raise SystemExit(f"Unexpected axioms for {name}: {sorted(used - ALLOWED)}")
    if not args.quick:
        run("lake", "env", "leanchecker", "--fresh", "-v", "TR0")
    print(f"Checked {len(THEOREMS)} public declarations; fresh replay: {not args.quick}")


if __name__ == "__main__":
    main()
