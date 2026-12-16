import P.ShafarevichVarieties.EffectiveDefinability.EncArr
import P.ShafarevichVarieties.EffectiveDefinability.AevalEqRange
set_option autoImplicit false

namespace EffectiveDefinability.AndNotSelfIffPrimrecTheory

theorem logHeightBound (P : ℕ → E → Prop) (b : ℕ → ℕ) (h : ValuationCondition id P) (hb : Primrec b) : ValuationCondition id fun (k : ℕ) t => ∀ n < b k, P (k.pair n) t := by
  obtain ⟨φ, h⟩ := h
  refine ⟨.supportEqAlgebraMap _ _ (degreeOfEqMinpoly hb) Primrec₂.right (.all φ), fun k t => ?_⟩
  simp only [subringInProof_4.IsSaturatedImpl, Nat.unpair_pair, h, id]

theorem valuationConditionAevalIdentity : EffectiveDefinability.subalgebraInProof_5.EncArrCondition_2 := fun s => ⟨{
  G := ValuationCondition id
  add := ⟨.supportEqAlgebraMap _ _ .id aevalIdentity_12 .add, fun _ _ => eq_comm⟩
  mul := ⟨.supportEqAlgebraMap _ _ .id aevalIdentity_12 .mul, fun _ _ => eq_comm⟩
  nat := fun p h => (logHeightBound (fun _ _ => False) _ ⟨.and .one (.not .one), fun _ _ => (and_not_self_iff _).symm⟩ (subMemSubmodule h).1).imp fun _ o k t => ((subMemSubmodule h).2 k).trans (o k t)
  not := fun _ ⟨φ, h⟩ => ⟨.not φ, fun k t => not_congr (h k t)⟩
  and := fun _ _ ⟨φ, h⟩ ⟨ψ, h'⟩ => ⟨.and φ ψ, fun k t => and_congr (h k t) (h' k t)⟩
  supportEqAlgebraMap := fun _ g v ⟨φ, h⟩ hg hvImpl => ⟨.supportEqAlgebraMap g v hg hvImpl φ, fun k t => h (g k) (t ∘ v k)⟩
  logHeightBound := logHeightBound
  all := fun P b ⟨φ, h⟩ hb => ⟨.not (.ex (.and (.supportEqAlgebraMap _ _ .id (Primrec₂.const 1) .add) (.not (.supportEqAlgebraMap _ _ .id (primrecInProof_21 hb) φ)))), fun k t =>
    (cellIff_3 (m := subalgebraInProof_5.normLeBoundedContinuousFunction) (fun _ _ _ => rfl) b k (P k) t).trans (not_congr (exists_congr fun _ => and_congr Iff.rfl (not_congr (h k _))))⟩
  search := fun P ⟨φ, h⟩ => s (fun a => P (Nat.pair a.1 a.2)) ⟨φ, fun _ e => h _ e⟩ }⟩

end EffectiveDefinability.AndNotSelfIffPrimrecTheory
