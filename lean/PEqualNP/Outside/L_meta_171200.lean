import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_171200_aux
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

def ckt : Circuit :=
  ⟨[⟨GateOp.not, [0]⟩, ⟨GateOp.or, [1, 6]⟩, ⟨GateOp.and, [7, 4]⟩, ⟨GateOp.and, [4, 8]⟩, ⟨GateOp.and, [3, 9]⟩, ⟨GateOp.or, [10, 5]⟩, ⟨GateOp.and, [11, 8]⟩], 12⟩

theorem main : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (15986934255942893568 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7) := by
  refine ⟨ckt, ?_, by decide, by decide +kernel⟩
  intro g hg
  simp only [ckt, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_171200_aux

theorem PEqualNP.Outside.L_meta_171200 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (15986934255942893568 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7) :=
  PEqualNP.Outside.L_meta_171200_aux.main
