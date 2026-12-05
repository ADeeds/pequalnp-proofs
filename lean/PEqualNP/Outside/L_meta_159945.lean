import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_159945_aux
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

def ckt : Circuit :=
  ⟨[⟨GateOp.or, [3, 1]⟩, ⟨GateOp.and, [5, 6]⟩, ⟨GateOp.and, [7, 4]⟩, ⟨GateOp.and, [2, 1]⟩, ⟨GateOp.or, [9, 3]⟩, ⟨GateOp.or, [8, 10]⟩, ⟨GateOp.or, [11, 3]⟩], 12⟩

theorem main : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18432388579310239680 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7) := by
  refine ⟨ckt, ?_, by decide, by decide +kernel⟩
  intro g hg
  simp only [ckt, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_159945_aux

theorem PEqualNP.Outside.L_meta_159945 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18432388579310239680 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7) :=
  PEqualNP.Outside.L_meta_159945_aux.main
