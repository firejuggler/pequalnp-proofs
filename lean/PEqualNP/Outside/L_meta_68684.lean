import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_68684
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PEqualNP.Represents

def C : Circuit := ⟨[⟨.or,[6,8]⟩,⟨.or,[6,10]⟩,⟨.or,[7,8]⟩,⟨.or,[14,9]⟩,⟨.or,[14,11]⟩,⟨.or,[7,11]⟩,⟨.or,[13,17]⟩,⟨.or,[9,17]⟩,⟨.and,[0,19]⟩,⟨.and,[1,15]⟩,⟨.and,[2,13]⟩,⟨.and,[3,18]⟩,⟨.and,[4,16]⟩,⟨.and,[5,12]⟩,⟨.or,[20,21]⟩,⟨.or,[26,22]⟩,⟨.or,[27,23]⟩,⟨.or,[28,24]⟩,⟨.or,[29,25]⟩], 30⟩

def isOK : GateOp → Bool
  | .and => true
  | .or => true
  | _ => false

theorem good : C.gates.all (fun g => isOK g.op && decide (g.inputs.length ≤ 2)) = true := by decide

end PEqualNP.Outside.L_meta_68684

theorem PEqualNP.Outside.L_meta_68684 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 21 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 6019683242 (6 * i.val + j.val)) C) := by
  refine ⟨PEqualNP.Outside.L_meta_68684.C, ?_, by decide, by decide, by decide⟩
  intro g hg
  have h := List.all_eq_true.mp PEqualNP.Outside.L_meta_68684.good g hg
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨h1, h2⟩ := h
  refine ⟨?_, h2⟩
  revert h1; cases g.op <;> simp [PEqualNP.Outside.L_meta_68684.isOK]
