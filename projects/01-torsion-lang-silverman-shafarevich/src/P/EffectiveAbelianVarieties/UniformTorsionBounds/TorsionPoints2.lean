import P.EffectiveAbelianVarieties.UniformTorsionBounds.ToGrpOfAdd2
import P.EffectiveAbelianVarieties.UniformTorsionBounds.MIdentity

set_option autoImplicit false
noncomputable section
namespace TorsionPoints.P.OfAddAddOfAddTheory
open AbelianSetting CategoryTheory AlgebraicGeometry MonObj TorsionPoints Matrix

variable {K : Ground} {A B : AbelianVariety K} {g g' : ℕ}

theorem toGrpInlInr (Φ : frameInProof A g) (Φ' : frameInProof B g') (X : ℕ)
    (hD : Dual (G := A.toGrp) (H := B.toGrp) Φ.t Φ'.t (Hom Φ.L Φ'.L ⊤)) (hT : MatrixZModCondition_4 Φ.L Φ'.L X) :
    FiniteLevelTate X A B := by
  obtain ⟨N, inlInr, hNX, hN⟩ := hT
  refine ⟨N, inlInr, hNX, fun n hn φ hφ hMem_20 => ?_⟩
  obtain ⟨m, rfl⟩ : ∃ m : ℕ+, (m : ℕ) = n := ⟨⟨n, Nat.pos_of_ne_zero hn⟩, rfl⟩
  have hdescInProof : ∀ p, Φ.t m (Multiplicative.ofAdd p) ^ (m : ℕ) = 1 :=
    fun p => ((Φ.mulEqIsOfFinOrder m).2 _).1 (MonoidHom.mem_range.2 ⟨_, rfl⟩)
  obtain ⟨M, hM⟩ := multiplicativeIdentity_3 (Φ.t m) (Φ'.t m) (Φ.mulEqIsOfFinOrder m).2 (Φ'.mulEqIsOfFinOrder m).1 (Φ'.mulEqIsOfFinOrder m).2 hφ
  have hc : ∀ s, M * fractionRingAlgebraMap m (Φ.L.ρ s) = fractionRingAlgebraMap m (Φ'.L.ρ s) * M := by
    intro s
    refine mIdentity_17 (Φ'.t m) (Φ'.mulEqIsOfFinOrder m).1 fun p => ?_
    rw [← mulVec_mulVec, ← mulVec_mulVec, ← hM, ← Φ'.law, ← hM, ← Φ.law]
    exact hMem_20 s _ (hdescInProof p)
  obtain ⟨a, haU, ha⟩ := hN m M hc
  obtain ⟨f, hf⟩ := hD.mor a haU
  refine ⟨f, fun P hP => ?_⟩
  obtain ⟨y, rfl⟩ := MonoidHom.mem_range.1 (((Φ.mulEqIsOfFinOrder m).2 P).2 hP)
  obtain ⟨p, rfl⟩ : ∃ p, Multiplicative.ofAdd p = y := ⟨Multiplicative.toAdd y, rfl⟩
  refine (hf m p).trans ?_
  rw [ha, smul_mulVec, ofAdd_nsmul, map_pow, ← hM]

theorem toGrpZXCondition (Φ : frameInProof A g) (X : ℕ)
    (hD : Dual (G := A.toGrp) (H := A.toGrp) Φ.t Φ.t (Hom Φ.L Φ.L ⊤)) (hI : ZXCondition Φ.L X) :
    CommutantGaloisSpan X A := by
  intro n hn
  obtain ⟨m, rfl⟩ : ∃ m : ℕ+, (m : ℕ) = n := ⟨⟨n, Nat.pos_of_ne_zero hn⟩, rfl⟩
  obtain ⟨N, inlInr, hNX, hN⟩ := hI m
  refine ⟨N, inlInr, hNX, fun φ hφ hcomImpl => ?_⟩
  have hdescInProof : ∀ p, Φ.t m (Multiplicative.ofAdd p) ^ (m : ℕ) = 1 :=
    fun p => ((Φ.mulEqIsOfFinOrder m).2 _).1 (MonoidHom.mem_range.2 ⟨_, rfl⟩)
  obtain ⟨M, hM⟩ := multiplicativeIdentity_3 (Φ.t m) (Φ.t m) (Φ.mulEqIsOfFinOrder m).2 (Φ.mulEqIsOfFinOrder m).1 (Φ.mulEqIsOfFinOrder m).2 hφ
  have hc : ∀ u ∈ Hom Φ.L Φ.L ⊤, M * adjoinEqA (ZMod m) u = adjoinEqA (ZMod m) u * M := by
    intro u hu
    obtain ⟨f, hf⟩ := hD.mor u hu
    refine mIdentity_17 (Φ.t m) (Φ.mulEqIsOfFinOrder m).1 fun p => ?_
    have h1 := hf m (M *ᵥ p)
    have h2 := hf m p
    have h3 := hcomImpl f (Φ.t m (Multiplicative.ofAdd p)) (hdescInProof p)
    rw [← mulVec_mulVec, ← mulVec_mulVec, ← hM, ← h1, ← hM, ← h2]
    exact h3
  obtain ⟨l, hl⟩ := hN M hc
  refine ⟨l, fun P hP => ?_⟩
  obtain ⟨y, rfl⟩ := MonoidHom.mem_range.1 (((Φ.mulEqIsOfFinOrder m).2 P).2 hP)
  obtain ⟨p, rfl⟩ : ∃ p, Multiplicative.ofAdd p = y := ⟨Multiplicative.toAdd y, rfl⟩
  rw [hM, ← map_pow, ← ofAdd_nsmul, ← smul_mulVec, hl]
  clear hl
  induction l with
  | nil => simp
  | cons s l ih =>
    simp only [List.map_cons, List.sum_cons, List.prod_cons, add_mulVec, ofAdd_add, map_mul]
    rw [ih, Φ.law]

end TorsionPoints.P.OfAddAddOfAddTheory

theorem TorsionPoints.P.torsionPoints_17 : TorsionPoints.ElimInrFrameCondition_2 := fun _ _ _ _ _ _ Φ Φ' X =>
  ⟨TorsionPoints.P.OfAddAddOfAddTheory.toGrpInlInr Φ Φ' X, TorsionPoints.P.OfAddAddOfAddTheory.toGrpZXCondition Φ X⟩
