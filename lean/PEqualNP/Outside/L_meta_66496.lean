import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_66496
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PEqualNP.Represents

def C : Circuit := ⟨[⟨.or,[0,1]⟩,⟨.or,[12,2]⟩,⟨.or,[13,3]⟩,⟨.or,[12,4]⟩,⟨.or,[2,4]⟩,⟨.or,[0,16]⟩,⟨.or,[16,5]⟩,⟨.and,[6,18]⟩,⟨.or,[7,10]⟩,⟨.and,[20,13]⟩,⟨.and,[8,15]⟩,⟨.and,[9,17]⟩,⟨.and,[11,14]⟩,⟨.or,[19,21]⟩,⟨.or,[25,22]⟩,⟨.or,[26,23]⟩,⟨.or,[27,24]⟩], 28⟩

def isOK : GateOp → Bool
  | .and => true
  | .or => true
  | _ => false

theorem good : C.gates.all (fun g => isOK g.op && decide (g.inputs.length ≤ 2)) = true := by decide

end PEqualNP.Outside.L_meta_66496

theorem PEqualNP.Outside.L_meta_66496 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 20 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 1300479422 (6 * i.val + j.val)) C) := by
  refine ⟨PEqualNP.Outside.L_meta_66496.C, ?_, by decide, by decide, by decide⟩
  intro g hg
  have h := List.all_eq_true.mp PEqualNP.Outside.L_meta_66496.good g hg
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨h1, h2⟩ := h
  refine ⟨?_, h2⟩
  revert h1; cases g.op <;> simp [PEqualNP.Outside.L_meta_66496.isOK]
