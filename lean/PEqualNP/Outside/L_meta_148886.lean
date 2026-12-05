import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_148886 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18446744073703980975 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 8) := by
  classical
  refine ⟨⟨[⟨PEqualNP.CircuitLowerBounds.GateOp.or, [3, 0]⟩,
      ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [2, 3]⟩,
      ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [5, 6]⟩,
      ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [8, 7]⟩,
      ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [2, 7]⟩,
      ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [10, 4]⟩,
      ⟨PEqualNP.CircuitLowerBounds.GateOp.not, [11]⟩,
      ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [12, 9]⟩], 13⟩, ?_, ?_, ?_⟩
  · intro g hg
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with h | h | h | h | h | h | h | h <;> subst h <;>
      refine ⟨by simp, by simp⟩
  · rfl
  · decide
