import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_74275
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PEqualNP.Represents

def C : Circuit := ⟨[⟨.or,[7,8]⟩,⟨.or,[5,6]⟩,⟨.or,[11,10]⟩,⟨.or,[11,9]⟩,⟨.or,[7,13]⟩,⟨.or,[8,13]⟩,⟨.and,[0,10]⟩,⟨.or,[1,2]⟩,⟨.and,[17,12]⟩,⟨.and,[3,14]⟩,⟨.and,[4,15]⟩,⟨.or,[16,18]⟩,⟨.or,[21,19]⟩,⟨.or,[22,20]⟩], 23⟩

def isOK : GateOp → Bool
  | .and => true
  | .or => true
  | _ => false

theorem good : C.gates.all (fun g => isOK g.op && decide (g.inputs.length ≤ 2)) = true := by decide

end PEqualNP.Outside.L_meta_74275

theorem PEqualNP.Outside.L_meta_74275 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 17 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 29081068 (5 * i.val + j.val)) C) := by
  refine ⟨PEqualNP.Outside.L_meta_74275.C, ?_, by decide, by decide, by decide⟩
  intro g hg
  have h := List.all_eq_true.mp PEqualNP.Outside.L_meta_74275.good g hg
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨h1, h2⟩ := h
  refine ⟨?_, h2⟩
  revert h1; cases g.op <;> simp [PEqualNP.Outside.L_meta_74275.isOK]
