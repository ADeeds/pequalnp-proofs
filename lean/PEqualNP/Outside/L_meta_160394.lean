import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_160394_aux
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

def ckt : Circuit :=
  ⟨[⟨GateOp.not, [5]⟩, ⟨GateOp.or, [6, 3]⟩, ⟨GateOp.not, [4]⟩, ⟨GateOp.or, [8, 1]⟩, ⟨GateOp.and, [7, 2]⟩, ⟨GateOp.or, [10, 9]⟩], 11⟩

theorem main : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18216216067732996095 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6) := by
  refine ⟨ckt, ?_, by decide, by decide +kernel⟩
  intro g hg
  simp only [ckt, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_160394_aux

theorem PEqualNP.Outside.L_meta_160394 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18216216067732996095 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6) :=
  PEqualNP.Outside.L_meta_160394_aux.main
