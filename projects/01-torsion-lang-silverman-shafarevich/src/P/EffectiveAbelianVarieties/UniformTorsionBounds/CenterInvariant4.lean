import P.EffectiveAbelianVarieties.UniformTorsionBounds.ToGrpOfAdd2

set_option autoImplicit false
noncomputable section
open AbelianSetting CategoryTheory MonObj Matrix Multiplicative MulAction

namespace TorsionPoints.P.ElimInrFrameCondition_3

section
variable {EvalEvalCondition β : Type} [Group EvalEvalCondition] [Fintype β] [DecidableEq β]

def ev (n : ℕ+) : TorsionPoints.subringZMod →+* ZMod n := (Pi.evalRingHom (fun N : ℕ+ => ZMod N) n).comp TorsionPoints.subringZMod.subtype

theorem spanIdentity_12 {κ : Type} (n : ℕ+) (u : Matrix κ β TorsionPoints.subringZMod) : TorsionPoints.fractionRingAlgebraMap n u = u.map (ev n) := rfl

def valuationStrictBound (L : TorsionPoints.EvenAevalIdentityValuationData EvalEvalCondition β) (n : ℕ+) : MulAction EvalEvalCondition (β → ZMod n) where
  smul s p := TorsionPoints.fractionRingAlgebraMap n (L.ρ s) *ᵥ p
  one_smul p := by
    change TorsionPoints.fractionRingAlgebraMap n (L.ρ 1) *ᵥ p = p
    rw [map_one, spanIdentity_12, Matrix.map_one _ (map_zero _) (map_one _), one_mulVec]
  mul_smul s t p := by
    change TorsionPoints.fractionRingAlgebraMap n (L.ρ (s * t)) *ᵥ p = TorsionPoints.fractionRingAlgebraMap n (L.ρ s) *ᵥ (TorsionPoints.fractionRingAlgebraMap n (L.ρ t) *ᵥ p)
    rw [map_mul, spanIdentity_12, spanIdentity_12, spanIdentity_12, Matrix.map_mul, mulVec_mulVec]

def pm (L : TorsionPoints.EvenAevalIdentityValuationData EvalEvalCondition β) (n : ℕ+) : EvalEvalCondition →* Equiv.Perm (β → ZMod n) :=
  letI := valuationStrictBound L n
  { toFun := MulAction.toPerm
    map_one' := Equiv.ext (one_smul EvalEvalCondition)
    map_mul' := fun s t => Equiv.ext (mul_smul s t) }

theorem torsionPointsIdentity (L : TorsionPoints.EvenAevalIdentityValuationData EvalEvalCondition β) (n : ℕ+) (s : EvalEvalCondition) (p : β → ZMod n) :
    pm L n s p = TorsionPoints.fractionRingAlgebraMap n (L.ρ s) *ᵥ p := rfl
end

theorem cardLeFramePre_2 {β : Type} [Fintype β] [DecidableEq β] (n : ℕ+) [Fact (n : ℕ).Prime]
    (hβ : Fintype.card β ≠ 0) (S : Subgroup (Equiv.Perm (β → ZMod n))) (hS : IsPGroup (n : ℕ) S)
    (h0 : ∀ x ∈ S, x 0 = 0) : ((n : ℕ) : ℕ∞) ≤ (fixedPoints S (β → ZMod n)).encard := by
  have hRangeNotMem : (n : ℕ) ∣ Nat.card (β → ZMod n) := by
    rw [Nat.card_eq_fintype_card, Fintype.card_fun, ZMod.card]
    exact dvd_pow_self _ hβ
  have h1 : Nat.card (β → ZMod n) % n = Nat.card (fixedPoints S (β → ZMod n)) % n :=
    hS.card_modEq_card_fixedPoints _
  have hHcoordEachIdentity : (n : ℕ) ∣ Nat.card (fixedPoints S (β → ZMod n)) :=
    Nat.dvd_of_mod_eq_zero (by rw [← h1]; exact Nat.mod_eq_zero_of_dvd hRangeNotMem)
  have hNeInProof : (fixedPoints S (β → ZMod n)).Nonempty := ⟨0, fun x => h0 x.1 x.2⟩
  have hfin : (fixedPoints S (β → ZMod n)).Finite := Set.toFinite _
  haveI := hNeInProof.to_subtype
  rw [← hfin.cast_ncard_eq, ← Nat.card_coe_set_eq]
  exact_mod_cast Nat.le_of_dvd Nat.card_pos hHcoordEachIdentity

theorem aevalEqU {K : Ground} {A : AbelianVariety K} {g : ℕ} (Φ : TorsionPoints.frameInProof A g) (n : ℕ+) (s : TorsionPoints.DualCondition K)
    (h : ∀ P : TorsionPoints.GeometricPoint A, P ^ (n : ℕ) = 1 → TorsionPoints.arithmeticAction s P = P) (p : SiegelModularVarieties.idealMvPowerSeries_2 g → ZMod n) :
    pm Φ.L n s p = p := by
  have e := Φ.law s n p
  rw [h (Φ.t n (ofAdd p)) (((Φ.mulEqIsOfFinOrder n).2 _).1 (MonoidHom.mem_range.2 ⟨_, rfl⟩))] at e
  rw [torsionPointsIdentity]
  exact (ofAdd.injective ((Φ.mulEqIsOfFinOrder n).1 e)).symm

theorem centerInvariant {K : Ground} {A : AbelianVariety K} {g : ℕ} (Φ : TorsionPoints.frameInProof A g) (hg : g ≠ 0) (n : ℕ+)
    (hn : (n : ℕ).Prime) (H : Subgroup (TorsionPoints.DualCondition K))
    (hs : ∀ s ∈ H, ∃ k : ℕ, ∀ P : TorsionPoints.GeometricPoint A, P ^ (n : ℕ) = 1 → TorsionPoints.arithmeticAction (s ^ (n : ℕ) ^ k) P = P) :
    ((n : ℕ) : ℕ∞) ≤ {P : TorsionPoints.GeometricPoint A | IsOfFinOrder P ∧ ∀ s ∈ H, TorsionPoints.arithmeticAction s P = P}.encard := by
  haveI := Fact.mk hn
  have hG : IsPGroup (n : ℕ) (H.map (pm Φ.L n)) := by
    rintro ⟨x, hx⟩
    obtain ⟨s, realInProof_43, rfl⟩ := Subgroup.mem_map.1 hx
    obtain ⟨k, hk⟩ := hs s realInProof_43
    refine ⟨k, Subtype.ext ?_⟩
    have e : pm Φ.L n (s ^ (n : ℕ) ^ k) = 1 := Equiv.ext (aevalEqU Φ n _ hk)
    rw [map_pow] at e
    simpa using e
  have hc : Fintype.card (SiegelModularVarieties.idealMvPowerSeries_2 g) ≠ 0 := by
    simp only [SiegelModularVarieties.idealMvPowerSeries_2, Fintype.card_sum, Fintype.card_fin]; omega
  have hinj : Set.InjOn (fun p : SiegelModularVarieties.idealMvPowerSeries_2 g → ZMod n => Φ.t n (ofAdd p))
      (fixedPoints (H.map (pm Φ.L n)) (SiegelModularVarieties.idealMvPowerSeries_2 g → ZMod n)) :=
    fun p _ q _ h => ofAdd.injective ((Φ.mulEqIsOfFinOrder n).1 h)
  refine (cardLeFramePre_2 n hc _ hG ?_).trans (hinj.encard_image.symm.le.trans (Set.encard_mono ?_))
  · intro x hx
    obtain ⟨s, -, rfl⟩ := Subgroup.mem_map.1 hx
    rw [torsionPointsIdentity, mulVec_zero]
  · rintro _ ⟨p, hp, rfl⟩
    refine ⟨isOfFinOrder_iff_pow_eq_one.2 ⟨(n : ℕ), n.pos,
      ((Φ.mulEqIsOfFinOrder n).2 _).1 (MonoidHom.mem_range.2 ⟨_, rfl⟩)⟩, fun s realInProof_43 => ?_⟩
    have e : pm Φ.L n s p = p := hp ⟨pm Φ.L n s, Subgroup.mem_map_of_mem _ realInProof_43⟩
    rw [torsionPointsIdentity] at e
    show TorsionPoints.arithmeticAction s (Φ.t n (ofAdd p)) = Φ.t n (ofAdd p)
    rw [Φ.law, e]

end TorsionPoints.P.ElimInrFrameCondition_3

open AbelianSetting in
theorem TorsionPoints.P.torsionPoints_21 (hW : TorsionPoints.CMFieldProperties) : TorsionPoints.ElimInrFrameCondition_3 := by
  intro K _ A _ Φ X hT hd l hl hs
  have h := TorsionPoints.P.ElimInrFrameCondition_3.centerInvariant Φ hd ⟨l, hl.pos⟩ hl (fixingSubgroup (TorsionPoints.DualCondition K) {ζ : Algebraic | IsOfFinOrder ζ})
    (fun s realInProof_43 => hs s fun ζ hζ => (mem_fixingSubgroup_iff _).1 realInProof_43 ζ hζ)
  have h' : (l : ℕ∞) ≤ _ := h
  have hsub : {P : TorsionPoints.GeometricPoint A | IsOfFinOrder P ∧
        ∀ s ∈ fixingSubgroup (TorsionPoints.DualCondition K) {ζ : Algebraic | IsOfFinOrder ζ}, TorsionPoints.arithmeticAction s P = P} ⊆
      {P : TorsionPoints.GeometricPoint A | IsOfFinOrder P ∧
        ∀ s : Algebraic ≃ₐ[K] Algebraic, (∀ x, TorsionPoints.IsCM x → s x = x) → TorsionPoints.arithmeticAction s P = P} :=
    fun P hP => ⟨hP.1, fun s hs' => hP.2 s ((mem_fixingSubgroup_iff _).2 fun ζ hζ => hs' ζ (hW.1 ζ hζ))⟩
  exact_mod_cast h'.trans ((Set.encard_mono hsub).trans hT.1)
