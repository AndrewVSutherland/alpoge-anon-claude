module
public import P.EllipticGaloisImages.TateParameters.WithTopAddValuation
public import P.EllipticGaloisImages.FrickeFunctions.PrimeZModCondition
public import P.EllipticGaloisImages.QExpansionPrinciple.IdealHasSumCondition
import P.EllipticGaloisImages.TateParameters.MvPolynomial
import P.EllipticGaloisImages.TateParameters.VAddIdentity2
import P.EllipticGaloisImages.TateParameters.PowerSeries
import P.EllipticGaloisImages.TateParameters.CoeffEqRange
import P.EllipticGaloisImages.QExpansionPrinciple.HeightOneSpectrumMembership
import P.EllipticGaloisImages.TateParameters.JInvIdentity
import P.EllipticGaloisImages.TateParameters.ModularFormModularFormClass
import P.EllipticGaloisImages.TorsionQExpansions.Isomorphic

@[expose] public section

namespace Corollaries

open AbcStatement IsDedekindDomain NumberField Real Module UpperHalfPlane Matrix
open scoped MatrixGroups Classical

@[instance_reducible]
private noncomputable def mulActionZMod_2 (p : ℕ) : MulAction SL(2, ℤ) (Fin 3 × (Fin 2 → ZMod p)) where
  smul g i := (i.1, (g.1.map ((↑) : ℤ → ZMod p)).mulVec i.2)
  one_smul i := by
    change (i.1, ((1 : SL(2, ℤ)).1.map ((↑) : ℤ → ZMod p)).mulVec i.2) = i
    simp
  mul_smul g h i := by
    change (i.1, ((g * h).1.map ((↑) : ℤ → ZMod p)).mulVec i.2) =
      (i.1, (g.1.map ((↑) : ℤ → ZMod p)).mulVec ((h.1.map ((↑) : ℤ → ZMod p)).mulVec i.2))
    rw [Matrix.mulVec_mulVec, Matrix.SpecialLinearGroup.coe_mul]
    exact congrArg (fun M => (i.1, M *ᵥ i.2)) (Matrix.map_mul (f := Int.castRingHom (ZMod p)))

private lemma zModNeZero_10 {p : ℕ} (g : SL(2, ℤ)) {b : Fin 2 → ZMod p} (hb : b ≠ 0) :
    (g.1.map ((↑) : ℤ → ZMod p)).mulVec b ≠ 0 := by
  intro h
  have hdetImpl : (g.1.map ((↑) : ℤ → ZMod p)).det = 1 := by
    rw [show g.1.map ((↑) : ℤ → ZMod p) = (Int.castRingHom (ZMod p)).mapMatrix g.1 from rfl,
      ← RingHom.map_det, Matrix.SpecialLinearGroup.det_coe, map_one]
  apply hb
  have := congrArg (Matrix.mulVec (g.1.map ((↑) : ℤ → ZMod p)).adjugate) h
  rwa [Matrix.mulVec_mulVec, Matrix.adjugate_mul, hdetImpl, one_smul, Matrix.one_mulVec,
    Matrix.mulVec_zero] at this

private lemma mvPolynomialIdentity_172 {ι R S : Type} [Fintype ι] [CommRing R] [CommRing S] (f : R →+* S)
    (E : Finset (Equiv.Perm ι)) (y : ι → R) :
    MvPolynomial.map f (mvPolynomialInProof_178 E y) = mvPolynomialInProof_178 E (f ∘ y) := by
  simp [mvPolynomialInProof_178, map_prod, map_sub, map_sum, map_mul]

private lemma valueEqZero_389 {Ω : Type} [Field Ω] (ν : AddValuation Ω (WithTop ℝ))
    {p : ℕ} (hp : 0 < p) {ω : Ω} (hω : ω ^ p = 1) : ν ω = 0 := by
  have hValueNeZero_18 : ω ≠ 0 := by
    rintro rfl
    rw [zero_pow hp.ne'] at hω
    exact zero_ne_one hω
  obtain ⟨c, hc⟩ := WithTop.ne_top_iff_exists.1 ((AddValuation.ne_top_iff ν).2 hValueNeZero_18)
  have h := congrArg ν hω
  rw [AddValuation.map_pow, AddValuation.map_one, ← hc, ← WithTop.coe_nsmul] at h
  have h' : (p : ℝ) * c = 0 := by
    rw [← nsmul_eq_mul]
    exact_mod_cast h
  rw [← hc, (mul_eq_zero.1 h').resolve_left (by exact_mod_cast hp.ne'), WithTop.coe_zero]

private lemma valueNonneg_150 {Ω : Type} [Field Ω] (ν : AddValuation Ω (WithTop ℝ))
    {p : ℕ} [Fact p.Prime] (κ : subringInProof_6 p →+* Ω) (z : subringInProof_6 p) : 0 ≤ ν (κ z) := by
  have hp0 : 0 < p := (Fact.out : p.Prime).pos
  obtain ⟨z, hz⟩ := z
  induction hz using Subring.closure_induction with
  | mem x hx =>
    rw [Set.mem_singleton_iff] at hx
    subst hx
    refine le_of_eq (valueEqZero_389 ν hp0 ?_).symm
    rw [← map_pow]
    have h1 : (⟨(ZMod.stdAddChar (1 : ZMod p) : ℂ), Subring.subset_closure rfl⟩ : subringInProof_6 p) ^ p
        = 1 := Subtype.ext (by
      change ((ZMod.stdAddChar (1 : ZMod p) : ℂ)) ^ p = 1
      rw [← AddChar.map_nsmul_eq_pow]
      simp)
    rw [h1, map_one]
  | zero =>
    have h : (⟨0, Subring.zero_mem _⟩ : subringInProof_6 p) = 0 := rfl
    rw [h, map_zero, AddValuation.map_zero]
    exact le_top
  | one =>
    have h : (⟨1, Subring.one_mem _⟩ : subringInProof_6 p) = 1 := rfl
    rw [h, map_one, AddValuation.map_one]
  | add x y hx hy ihx ihy =>
    have h : (⟨x + y, Subring.add_mem _ hx hy⟩ : subringInProof_6 p) = ⟨x, hx⟩ + ⟨y, hy⟩ := rfl
    rw [h, map_add]
    exact le_trans (le_min ihx ihy) (AddValuation.map_add _ _ _)
  | neg x hx ih =>
    have h : (⟨-x, Subring.neg_mem _ hx⟩ : subringInProof_6 p) = -⟨x, hx⟩ := rfl
    rw [h, map_neg, AddValuation.map_neg]
    exact ih
  | mul x y hx hy ihx ihy =>
    have h : (⟨x * y, Subring.mul_mem _ hx hy⟩ : subringInProof_6 p) = ⟨x, hx⟩ * ⟨y, hy⟩ := rfl
    rw [h, map_mul, AddValuation.map_mul]
    exact add_nonneg ihx ihy

variable {F L : Type} [Field F] [NumberField F] [Field L] [NumberField L] [Algebra F L]
  [FiniteDimensional F L] [IsGalois F L]

theorem vAddIdentity_6
    (withTopInProof_6 : PrimeZModCondition_2) (withTopInProof_5 : PrimeZModCondition) (evalInProof_32 : PrimeZModCondition_5) (extInProof_6 : PrimeZModCondition_4)
    (hBallMembership_2 : PrimeZModCondition_3) (withTopInProof_4 : SubringMulActionCondition) (hgateInProof : PrimeMatrixCondition_2) (withTopInProof_7 : CorollariesCondition)
    (hXMemO : AnalyticOrderAtOfComplexCondition) (hJImpl : PeriodPairCondition) (hVarsSubsetV : ValuationPolynomialCondition) (hQ1Impl : IdealHasSumCondition_2)
    (hAddLeS : IdealEquivCondition) (hQ2Impl : IdealHasSumCondition)
    {W : WeierstrassCurve F} (hΔ : W.Δ ≠ 0) {p : ℕ} [Fact p.Prime] (hp : 1000 ≤ p) {ι : L →+* ℂ}
    {ζ : L} (hζ : IsPrimitiveRoot ζ p) (P : NumberFieldMvPolynomialCondition F L W p ι ζ)
    {w : HeightOneSpectrum (𝓞 L)} {v : HeightOneSpectrum (𝓞 F)} (hwv : AsIdealComapCondition w v)
    (hValuationEqOne_2 : vAdd v (6 * p : F) = 0) (hvImpl : 0 < -vAdd v (jInv W) ∧ -vAdd v (jInv W) < p)
    {Ω : Type} [Field Ω] [IsAlgClosed Ω] [Algebra L Ω] (ν : AddValuation Ω (WithTop ℝ))
    (hν : ∀ y : L, y ≠ 0 → ν (algebraMap L Ω y) = ((vAdd w y : ℝ) : WithTop ℝ))
    (κ : subringInProof_6 p →+* L) (hκ : ∀ z, ι (κ z) = z) (Λ : ℝ) :
    ∃ (q : F) (x : Ω) (g : SL(2, ℤ)), vAdd v q = -vAdd v (jInv W) ∧
      x ^ p = algebraMap L Ω (algebraMap F L q) ∧
      ν x = (((asIdealRamificationIdx (F := F) w : ℝ) * (-vAdd v (jInv W) : ℤ) / p : ℝ) :
        WithTop ℝ) ∧
      ZModSubringCondition P.e ν κ x g Λ := by
  have hpP : p.Prime := Fact.out
  have hp0 : 0 < p := hpP.pos
  let := mulActionZMod_2 p
  let Ξ : Fin 3 × (Fin 2 → ZMod p) → ℍ → ℂ := fun i τ =>
    if i.2 = 0 then 0 else (corollariesInProof_2 i.1 p : ℂ) * periodPair_2 i.1 p i.2 τ
  have hexpImpl : ∀ i, ∃ β : ℕ → ℂ, (∀ n, β n ∈ subringInProof_6 p) ∧ MDiffHasSumCondition p p (Ξ i) β := by
    intro i
    by_cases hb : i.2 = 0
    · have h0 : Ξ i = fun _ => 0 := funext fun τ => by simp [Ξ, hb]
      refine ⟨0, fun _ => zero_mem _, ?_⟩
      rw [h0]
      exact ⟨mdifferentiable_const, fun τ => by simp [hasSum_zero]⟩
    · obtain ⟨β, hβ, hE⟩ := withTopInProof_5 i.1 p i.2 hb
      have h1 : Ξ i = fun τ => (corollariesInProof_2 i.1 p : ℂ) * periodPair_2 i.1 p i.2 τ :=
        funext fun τ => by simp [Ξ, hb]
      exact ⟨β, hβ, h1 ▸ hE⟩
  have hinv : ∀ (g : SL(2, ℤ)) i τ, Ξ (g • i) (g • τ) = Ξ i τ := by
    intro g i τ
    change Ξ (i.1, (g.1.map ((↑) : ℤ → ZMod p)).mulVec i.2) (g • τ) = Ξ i τ
    by_cases hb : i.2 = 0
    · simp [Ξ, hb]
    · simp only [Ξ, hb, zModNeZero_10 g hb, ↓reduceIte]
      rw [withTopInProof_6 i.1 p g i.2 τ]
  obtain ⟨H, hH⟩ := withTopInProof_4 (subringInProof_6 p) (Fin 3 × (Fin 2 → ZMod p)) p p Ξ hp0 hexpImpl hinv
  obtain ⟨E, naturalInProof_39, hE1, hHImpl⟩ : ∃ E : Finset (Equiv.Perm (Fin 3 × (Fin 2 → ZMod p))),
      (∀ e ∈ E, ∃ g : SL(2, ℤ), ∀ b, g • b = e b) ∧ 1 ∈ E ∧ ∀ τ : ℍ,
        mvPolynomialInProof_178 E (fun i => Ξ i τ) =
          MvPolynomial.map (Polynomial.eval₂RingHom (subringInProof_6 p).subtype (modularFormDiscriminant τ)) H := by
    refine ⟨_, ?_, ?_, hH⟩
    · intro e he
      exact (Finset.mem_filter.1 he).2
    · exact Finset.mem_filter.2 ⟨by convert Finset.mem_univ _, 1, fun b => one_smul _ b⟩
  choose β hSubringMembership_2 hNotMemEraseIdentity using hexpImpl
  let S : Fin 3 × (Fin 2 → ZMod p) → PowerSeries (subringInProof_6 p) :=
    fun i => PowerSeries.mk fun r => ⟨β i r, hSubringMembership_2 i r⟩
  have hS : ∀ i, HasSumPowerSeriesCondition p p (Ξ i) ((S i).map (subringInProof_6 p).subtype) := by
    intro i τ
    simpa [S, PowerSeries.coeff_map] using (hNotMemEraseIdentity i).2 τ
  obtain ⟨c, hc0, hc⟩ := modularFormModularFormClass
  have hform := coeffEqRange_4 hp0 E Ξ S hS H hHImpl c hc0 hc
  let periodPairDerivWeierstrassP : Fin 3 × (Fin 2 → ZMod p) → L := fun i =>
    if i.2 = 0 then 0 else (corollariesInProof_2 i.1 p : L) * algebraMapXRep P.e i.1 i.2
  have hGermIdentity : modularFormDiscriminant P.τ = ι (algebraMap F L (jInv W)) := by
    obtain ⟨Λ₀, hRestrictScalarsEqBy, hτ, -⟩ := P.lattice
    have hValueNeZero_15 : (W.map (ι.comp (algebraMap F L))).Δ ≠ 0 := by
      rw [WeierstrassCurve.map_Δ]
      exact (map_ne_zero _).2 hΔ
    rw [jInvIdentity hJImpl _ hValueNeZero_15 Λ₀ hRestrictScalarsEqBy P.τ hτ]
    simp [jInv, WeierstrassCurve.map_c₄, WeierstrassCurve.map_Δ]
  have hAlgebraMapNeRoot_2 : ι.comp κ = (subringInProof_6 p).subtype := RingHom.ext hκ
  have hyL : mvPolynomialInProof_178 E periodPairDerivWeierstrassP =
      MvPolynomial.map (Polynomial.eval₂RingHom κ (algebraMap F L (jInv W))) H := by
    apply MvPolynomial.map_injective ι ι.injective
    rw [mvPolynomialIdentity_172, MvPolynomial.map_map]
    have e1 : ι.comp (Polynomial.eval₂RingHom κ (algebraMap F L (jInv W))) =
        Polynomial.eval₂RingHom (subringInProof_6 p).subtype (modularFormDiscriminant P.τ) :=
      Polynomial.ringHom_ext (fun a => by simp [← hAlgebraMapNeRoot_2]) (by simp [hGermIdentity])
    have e2 : ⇑ι ∘ periodPairDerivWeierstrassP = fun i => Ξ i P.τ := by
      funext i
      by_cases hb : i.2 = 0
      · simp [periodPairDerivWeierstrassP, Ξ, hb]
      · simp [periodPairDerivWeierstrassP, Ξ, hb, periodPairIdentity hΔ P i.1 hb]
    rw [e1, e2, hHImpl]
  let subringAlgebraMap_2 : subringInProof_6 p →+* Ω := (algebraMap L Ω).comp κ
  let J₀ : Ω := algebraMap L Ω (algebraMap F L (jInv W))
  let y : Fin 3 × (Fin 2 → ZMod p) → Ω := fun i => algebraMap L Ω (periodPairDerivWeierstrassP i)
  have hy : mvPolynomialInProof_178 E y = MvPolynomial.map (Polynomial.eval₂RingHom subringAlgebraMap_2 J₀) H := by
    have h := congrArg (MvPolynomial.map (algebraMap L Ω)) hyL
    rw [mvPolynomialIdentity_172, MvPolynomial.map_map] at h
    have e3Impl : (algebraMap L Ω).comp (Polynomial.eval₂RingHom κ (algebraMap F L (jInv W))) =
        Polynomial.eval₂RingHom subringAlgebraMap_2 J₀ :=
      Polynomial.ringHom_ext (fun a => by
        simp only [RingHom.comp_apply, Polynomial.coe_eval₂RingHom, Polynomial.eval₂_C]
        rfl) (by
        simp only [RingHom.comp_apply, Polynomial.coe_eval₂RingHom, Polynomial.eval₂_X]
        rfl)
    rw [show y = (algebraMap L Ω) ∘ periodPairDerivWeierstrassP from rfl, h, e3Impl]
  have hκν : ∀ z, 0 ≤ ν (subringAlgebraMap_2 z) := valueNonneg_150 ν subringAlgebraMap_2
  have he : 0 < asIdealRamificationIdx (F := F) w := by
    unfold asIdealRamificationIdx
    exact Ideal.ramificationIdx_pos _ _
  have hAlgebraMapIdentity_67 : ∀ z : F, z ≠ 0 → ν (algebraMap L Ω (algebraMap F L z)) =
      (((asIdealRamificationIdx (F := F) w * vAdd v z : ℤ) : ℝ) : WithTop ℝ) := by
    intro z hz
    rw [hν _ ((map_ne_zero _).2 hz), vAddIdentity hwv]
  set Λ₀ : ℝ := max Λ 0 with hRestrictScalarsEqBy
  have hLeMaxRightIdentity_9 : 0 ≤ Λ₀ := le_max_right _ _
  have hEcImpl : (0 : ℝ) < E.card := by exact_mod_cast Finset.card_pos.2 ⟨1, hE1⟩
  set Λ₁ : ℝ := E.card * Λ₀ with cardInProof_133
  have hMulNonnegIdentity_8 : 0 ≤ Λ₁ := mul_nonneg hEcImpl.le hLeMaxRightIdentity_9
  obtain ⟨q, hq, hFK, coeffCondition_101⟩ := vAddIdentity_14 v hvImpl.1 c hc0 (⌈Λ₁⌉₊ : ℤ)
  have hq0Impl : q ≠ 0 := by
    rintro rfl
    have h0 : vAdd v (0 : F) = 0 := by simp [vAdd]
    have := hvImpl.1
    rw [h0] at hq
    omega
  have hkeyImpl : ∀ d : F, d ≠ 0 → ((⌈Λ₁⌉₊ : ℕ) : ℤ) ≤ vAdd v d →
      ((Λ₁ : ℝ) : WithTop ℝ) ≤ ν (algebraMap L Ω (algebraMap F L d)) := by
    intro d hd h
    rw [hAlgebraMapIdentity_67 d hd, WithTop.coe_le_coe]
    push_cast
    have hordImpl : (⌈Λ₁⌉₊ : ℝ) ≤ (vAdd v d : ℝ) := by exact_mod_cast h
    have he1 : (1 : ℝ) ≤ (asIdealRamificationIdx (F := F) w : ℝ) := by exact_mod_cast he
    have hnn : 0 ≤ (vAdd v d : ℝ) := le_trans (Nat.cast_nonneg _) hordImpl
    nlinarith [Nat.le_ceil Λ₁]
  have hQEqMul : algebraMap L Ω (algebraMap F L q) ≠ 0 :=
    (map_ne_zero _).2 ((map_ne_zero _).2 hq0Impl)
  obtain ⟨x, hx⟩ := IsAlgClosed.exists_pow_nat_eq (algebraMap L Ω (algebraMap F L q)) hp0
  have hx0 : x ≠ 0 := by
    rintro rfl
    rw [zero_pow hp0.ne'] at hx
    exact hQEqMul hx.symm
  set ℓ : ℝ := (asIdealRamificationIdx (F := F) w : ℝ) * (-vAdd v (jInv W) : ℤ) / p with hℓ
  have hValueNonneg_25 : 0 < ℓ := by
    rw [hℓ]
    have h1 : (0 : ℝ) < ((-vAdd v (jInv W) : ℤ) : ℝ) := by exact_mod_cast hvImpl.1
    have h2 : (0 : ℝ) < (asIdealRamificationIdx (F := F) w : ℝ) := by exact_mod_cast he
    have h3 : (0 : ℝ) < p := by exact_mod_cast hp0
    positivity
  have hMulLeSub : ν x = ((ℓ : ℝ) : WithTop ℝ) := by
    have h1 := congrArg ν hx
    rw [AddValuation.map_pow, hAlgebraMapIdentity_67 q hq0Impl, hq] at h1
    obtain ⟨t, ht⟩ := WithTop.ne_top_iff_exists.1 ((AddValuation.ne_top_iff ν).2 hx0)
    rw [← ht] at h1 ⊢
    rw [← WithTop.coe_nsmul, WithTop.coe_eq_coe, nsmul_eq_mul] at h1
    rw [WithTop.coe_eq_coe, hℓ, eq_div_iff (by exact_mod_cast hp0.ne')]
    push_cast at h1 ⊢
    linarith
  have hxpos : 0 < ν x := by
    rw [hMulLeSub]
    exact_mod_cast hValueNonneg_25
  have hJImpl : ∃ D₀ : ℕ, ∀ D, D₀ ≤ D → ((Λ₁ : ℝ) : WithTop ℝ) ≤
      ν (x ^ p * J₀ - ∑ i ∈ Finset.range (D + 1), (c i : Ω) * x ^ (p * i)) := by
    refine ⟨hFK, fun D hD => ?_⟩
    have e1 : x ^ p * J₀ - ∑ i ∈ Finset.range (D + 1), (c i : Ω) * x ^ (p * i) =
        algebraMap L Ω (algebraMap F L
          (q * jInv W - ∑ i ∈ Finset.range (D + 1), (c i : F) * q ^ i)) := by
      simp only [map_sub, map_mul, map_sum, map_pow, map_intCast, pow_mul, hx, J₀]
    rw [e1]
    by_cases h0 : q * jInv W - ∑ i ∈ Finset.range (D + 1), (c i : F) * q ^ i = 0
    · rw [h0, map_zero, map_zero, AddValuation.map_zero]
      exact le_top
    · exact hkeyImpl _ h0 ((coeffCondition_101 D hD).resolve_left h0)
  obtain ⟨D₀, hFactorialIdentity⟩ := withTopLeCoeff ν subringAlgebraMap_2 hκν E H S hp0 c hform hxpos hy hMulNonnegIdentity_8 hJImpl
  set D₁ : ℕ := max D₀ ⌈Λ₀ / ℓ⌉₊ with hPowBound_73
  have htail : Λ₀ ≤ ((D₁ + 1 : ℕ) : ℝ) * ℓ := by
    have h1 : Λ₀ / ℓ ≤ (D₁ : ℝ) := le_trans (Nat.le_ceil _) (by exact_mod_cast le_max_right _ _)
    rw [div_le_iff₀ hValueNonneg_25] at h1
    push_cast
    nlinarith
  have htermImpl : ∀ (a : subringInProof_6 p) (r : ℕ), (((r * ℓ : ℝ)) : WithTop ℝ) ≤ ν (subringAlgebraMap_2 a * x ^ r) := by
    intro a r
    rw [AddValuation.map_mul, AddValuation.map_pow, hMulLeSub, ← WithTop.coe_nsmul, nsmul_eq_mul]
    exact le_add_of_nonneg_left (hκν a)
  let z : Fin 3 × (Fin 2 → ZMod p) → Ω := fun i =>
    ∑ r ∈ Finset.range (D₁ + 1), subringAlgebraMap_2 (PowerSeries.coeff r (S i)) * x ^ r
  have hz : ∀ i, 0 ≤ ν (z i) := fun i => AddValuation.map_le_sum ν fun r _ =>
    le_trans (WithTop.coe_nonneg.2 (mul_nonneg (Nat.cast_nonneg r) hValueNonneg_25.le)) (htermImpl _ r)
  obtain ⟨e, heE, hmatchImpl⟩ := cardLeSub ν hE1 (y := fun i => x ^ p * y i)
    (z := z) hz hMulNonnegIdentity_8 (hFactorialIdentity D₁ (le_max_left _ _))
  have hCardIdentity_54 : Λ₁ / E.card = Λ₀ := by
    rw [cardInProof_133]
    field_simp
  obtain ⟨g, hg⟩ := naturalInProof_39 e heE
  refine ⟨q, x, g, hq, hx, hMulLeSub, ?_⟩
  intro k a β' ha hβ'
  refine ⟨D₁, fun D hD => ?_⟩
  refine le_trans (WithTop.coe_le_coe.2 (le_max_left Λ 0)) ?_
  set b := (g.1.map ((↑) : ℤ → ZMod p)).mulVec a with hb
  have hb0Impl : b ≠ 0 := zModNeZero_10 g ha
  have heiImpl : e (k, a) = (k, b) := (hg (k, a)).symm
  have hcoefImpl : ∀ r, PowerSeries.coeff r (S (k, b)) = β' r := by
    have h1 : HasSumPowerSeriesCondition p p (Ξ (k, b)) (PowerSeries.mk fun r => (β' r : ℂ)) := by
      have e1 : Ξ (k, b) = fun τ => (corollariesInProof_2 k p : ℂ) * periodPair_2 k p b τ :=
        funext fun τ => by simp [Ξ, hb0Impl]
      intro τ
      rw [e1]
      simpa using hβ'.2 τ
    have h2 := HasSumPowerSeriesCondition.isomorphicImpl hp0 (hS (k, b)) h1
    intro r
    apply Subtype.ext
    have h3 := congrArg (PowerSeries.coeff r) h2
    simpa [PowerSeries.coeff_map] using h3
  have hm := hmatchImpl (k, a)
  rw [hCardIdentity_54, heiImpl] at hm
  have hAlgebraMapIdentity_95 : y (k, a) = algebraMap L Ω ((corollariesInProof_2 k p : L) * algebraMapXRep P.e k a) := by
    simp [y, periodPairDerivWeierstrassP, ha]
  have hz' : z (k, b) = ∑ r ∈ Finset.range (D₁ + 1), subringAlgebraMap_2 (β' r) * x ^ r := by
    simp [z, hcoefImpl]
  have hsplit : algebraMap L Ω ((corollariesInProof_2 k p : L) * algebraMapXRep P.e k a) * x ^ p -
      ∑ i ∈ Finset.range (D + 1), algebraMap L Ω (κ (β' i)) * x ^ i =
      (x ^ p * y (k, a) - z (k, b)) - ∑ i ∈ Finset.Ico (D₁ + 1) (D + 1), subringAlgebraMap_2 (β' i) * x ^ i := by
    rw [hAlgebraMapIdentity_95, hz', ← Finset.sum_range_add_sum_Ico _ (Nat.succ_le_succ hD)]
    simp only [subringAlgebraMap_2, RingHom.comp_apply]
    ring
  rw [hsplit]
  refine le_trans (le_min hm ?_) (AddValuation.map_sub _ _ _)
  refine AddValuation.map_le_sum ν fun i hi => le_trans ?_ (htermImpl _ i)
  have hi' : D₁ + 1 ≤ i := (Finset.mem_Ico.1 hi).1
  have h4 : ((D₁ + 1 : ℕ) : ℝ) * ℓ ≤ (i : ℝ) * ℓ :=
    mul_le_mul_of_nonneg_right (by exact_mod_cast hi') hValueNonneg_25.le
  exact WithTop.coe_le_coe.2 (le_trans htail h4)


end Corollaries
