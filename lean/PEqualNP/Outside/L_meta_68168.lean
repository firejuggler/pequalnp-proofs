import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_68168
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PEqualNP.Represents

def C : Circuit := ⟨[⟨.or,[6,7]⟩,⟨.or,[12,11]⟩,⟨.or,[9,10]⟩,⟨.or,[8,14]⟩,⟨.or,[12,14]⟩,⟨.or,[13,8]⟩,⟨.or,[17,10]⟩,⟨.or,[6,11]⟩,⟨.or,[19,8]⟩,⟨.or,[20,9]⟩,⟨.or,[7,10]⟩,⟨.and,[0,13]⟩,⟨.and,[1,16]⟩,⟨.and,[2,15]⟩,⟨.and,[3,22]⟩,⟨.and,[4,21]⟩,⟨.and,[5,18]⟩,⟨.or,[23,24]⟩,⟨.or,[29,25]⟩,⟨.or,[30,26]⟩,⟨.or,[31,27]⟩,⟨.or,[32,28]⟩], 33⟩

def isOK : GateOp → Bool
  | .and => true
  | .or => true
  | _ => false

theorem good : C.gates.all (fun g => isOK g.op && decide (g.inputs.length ≤ 2)) = true := by decide

end PEqualNP.Outside.L_meta_68168

theorem PEqualNP.Outside.L_meta_68168 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 25 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 59815610083 (6 * i.val + j.val)) C) := by
  refine ⟨PEqualNP.Outside.L_meta_68168.C, ?_, by decide, by decide, by decide⟩
  intro g hg
  have h := List.all_eq_true.mp PEqualNP.Outside.L_meta_68168.good g hg
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨h1, h2⟩ := h
  refine ⟨?_, h2⟩
  revert h1; cases g.op <;> simp [PEqualNP.Outside.L_meta_68168.isOK]
