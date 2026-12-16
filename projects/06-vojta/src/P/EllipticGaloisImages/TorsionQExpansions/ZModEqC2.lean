module
public import P.EllipticGaloisImages.TorsionQExpansions.DetDetIdentityCondition
public import P.EllipticGaloisImages.TorsionQExpansions.PowerSeriesEqPow2
public import P.EllipticGaloisImages.TorsionQExpansions.NegNegNe2
public import P.EllipticGaloisImages.TorsionQExpansions.Corollaries2
public import P.EllipticGaloisImages.TorsionQExpansions.PeriodPairNeZero
public import P.EllipticGaloisImages.TorsionQExpansions.PrimeZModCondition

@[expose] public section

namespace Corollaries.GenElimCondition

open UpperHalfPlane Complex Real
open scoped MatrixGroups Manifold

private abbrev OpenRedCarrier (p : ℕ) : Type :=
  {x : (Fin 2 → ZMod p) × (Fin 2 → ZMod p) // x.1 ≠ 0 ∧ x.2 ≠ 0 ∧ x.1 ≠ x.2 ∧ x.1 ≠ -x.2}

private instance (p : ℕ) [Fact (1 < p)] : Fintype (OpenRedCarrier p) := Subtype.fintype _

private instance (p : ℕ) : DecidableEq (OpenRedCarrier p) := Subtype.instDecidableEq

private lemma castInProof_9 (p : ℕ) (g h : SL(2, ℤ)) :
    (g * h).1.map ((↑) : ℤ → ZMod p) = g.1.map (↑) * h.1.map (↑) := by
  rw [Matrix.SpecialLinearGroup.coe_mul]
  exact Matrix.map_mul (f := Int.castRingHom (ZMod p))

private lemma zModEqOne_12 (p : ℕ) : (1 : SL(2, ℤ)).1.map ((↑) : ℤ → ZMod p) = 1 := by
  rw [Matrix.SpecialLinearGroup.coe_one]
  exact Matrix.map_one _ Int.cast_zero Int.cast_one

private lemma injectiveZMod (p : ℕ) (g : SL(2, ℤ)) :
    Function.Injective ((g.1.map ((↑) : ℤ → ZMod p)).mulVec) := by
  intro u w h
  have h' := congrArg ((g⁻¹).1.map ((↑) : ℤ → ZMod p)).mulVec h
  rwa [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, ← castInProof_9, inv_mul_cancel, zModEqOne_12,
    Matrix.one_mulVec, Matrix.one_mulVec] at h'

private def zModMulVec_2 (p : ℕ) (g : SL(2, ℤ)) (x : OpenRedCarrier p) : OpenRedCarrier p :=
  ⟨((g.1.map ((↑) : ℤ → ZMod p)).mulVec x.1.1, (g.1.map ((↑) : ℤ → ZMod p)).mulVec x.1.2), by
    obtain ⟨h₁, h₂, h₃, h₄⟩ := x.2
    have hi := injectiveZMod p g
    refine ⟨fun h => h₁ (hi (h.trans (Matrix.mulVec_zero _).symm)),
      fun h => h₂ (hi (h.trans (Matrix.mulVec_zero _).symm)), fun h => h₃ (hi h),
      fun h => h₄ (hi (by rw [Matrix.mulVec_neg]; exact h))⟩⟩

private instance mulActionZMod_2 (p : ℕ) : MulAction SL(2, ℤ) (OpenRedCarrier p) where
  smul := zModMulVec_2 p
  one_smul x := by
    change zModMulVec_2 p 1 x = x
    apply Subtype.ext
    simp only [zModMulVec_2, zModEqOne_12, Matrix.one_mulVec]
  mul_smul g h x := by
    change zModMulVec_2 p (g * h) x = zModMulVec_2 p g (zModMulVec_2 p h x)
    apply Subtype.ext
    simp only [zModMulVec_2, castInProof_9, Matrix.mulVec_mulVec]

private lemma zModMulVec_3 (p : ℕ) (g : SL(2, ℤ)) (x : OpenRedCarrier p) :
    (g • x).1 = ((g.1.map ((↑) : ℤ → ZMod p)).mulVec x.1.1,
      (g.1.map ((↑) : ℤ → ZMod p)).mulVec x.1.2) := rfl

private lemma zModEqPeriodPair_3 (p : ℕ) [Fact (1 < p)] (g : SL(2, ℤ)) (a b : Fin 2 → ZMod p) (τ : ℍ) :
    periodPair_9 p ((g.1.map ((↑) : ℤ → ZMod p)).mulVec a) ((g.1.map ((↑) : ℤ → ZMod p)).mulVec b)
      (g • τ) = periodPair_9 p a b τ := by
  have hΔ := (periodPairIdentity_2 g τ).2.2
  have hF : corollariesInProof_15 g τ ≠ 0 := by
    intro h
    have := periodPairNeZero (g • τ)
    rw [hΔ, h] at this
    simp at this
  have hD := periodPairNeZero τ
  simp only [periodPair_9, zModEqPow, hΔ]
  field_simp

private lemma valueNeZero_151 (p : ℕ) [Fact (1 < p)] (x : OpenRedCarrier p) (τ : ℍ) :
    (p : ℂ) ^ 24 * periodPair_9 p x.1.1 x.1.2 τ ≠ 0 := by
  obtain ⟨h₁, h₂, h₃, h₄⟩ := x.2
  have hp : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (outInProof p).ne_zero
  refine mul_ne_zero (pow_ne_zero _ hp) (div_ne_zero (pow_ne_zero _ ?_)
    (pow_ne_zero _ (periodPairNeZero τ)))
  exact sub_ne_zero.2 (negNegNe p _ _ h₁ h₂ h₃ h₄ τ)

private lemma evalEqCoeff_7 (P : Polynomial ℂ) (h : ∀ z, P.eval z ≠ 0) (z : ℂ) :
    P.eval z = P.coeff 0 := by
  have hd : P.degree ≤ 0 := by
    by_contra hd
    obtain ⟨w, hw⟩ := Complex.exists_root (lt_of_not_ge hd)
    exact h w hw
  rw [Polynomial.eq_C_of_degree_le_zero hd]
  simp

private lemma prodEqC {ι : Type} [Fintype ι] (A : Subring ℂ)
    (f : ι → ℍ → ℂ) (E : Finset (Equiv.Perm ι)) (H : MvPolynomial (Option ι) (Polynomial A))
    (hH : ∀ τ : ℍ, ∏ e ∈ E, (MvPolynomial.X none - ∑ a, MvPolynomial.X (some a) *
      MvPolynomial.C (f (e a) τ)) = MvPolynomial.map (Polynomial.eval₂RingHom A.subtype (modularFormDiscriminant τ)) H)
    (hJImpl : ∀ z : ℂ, ∃ τ : ℍ, modularFormDiscriminant τ = z) (hNeInProof : ∀ y τ, f y τ ≠ 0) (y : ι) :
    ∃ c : ℂ, ∀ τ, ∏ e ∈ E, f (e y) τ = c := by
  classical
  let v : Option ι → ℂ := fun i => if i = some y then 1 else 0
  let P : Polynomial ℂ := MvPolynomial.eval₂ (Polynomial.mapRingHom A.subtype)
    (fun i => Polynomial.C (v i)) H
  have hP : ∀ τ, ∏ e ∈ E, -f (e y) τ = P.eval (modularFormDiscriminant τ) := by
    intro τ
    have h := congrArg (MvPolynomial.eval v) (hH τ)
    rw [map_prod, MvPolynomial.eval_map] at h
    have hL : ∀ e : Equiv.Perm ι, MvPolynomial.eval v (MvPolynomial.X none -
        ∑ a, MvPolynomial.X (some a) * MvPolynomial.C (f (e a) τ)) = -f (e y) τ := by
      intro e
      simp [v, Finset.sum_ite_eq']
    rw [Finset.prod_congr rfl (fun e _ => hL e)] at h
    rw [h, Polynomial.eval, ← Polynomial.coe_eval₂RingHom, MvPolynomial.eval₂_comp_left]
    congr 1
    · ext q <;> simp
    · ext i
      simp
  have hPNeBot : ∀ z, P.eval z ≠ 0 := by
    intro z
    obtain ⟨τ, rfl⟩ := hJImpl z
    rw [← hP τ, Finset.prod_neg]
    exact mul_ne_zero (pow_ne_zero _ (by norm_num))
      (Finset.prod_ne_zero_iff.2 fun e _ => hNeInProof (e y) τ)
  refine ⟨(-1) ^ E.card * P.coeff 0, fun τ => ?_⟩
  rw [← evalEqCoeff_7 P hPNeBot (modularFormDiscriminant τ), ← hP τ, Finset.prod_neg, ← mul_assoc, ← mul_pow]
  simp

private lemma cardEqProd_3 {ι : Type} [Fintype ι] (f : ι → ℍ → ℂ) (E : Finset (Equiv.Perm ι))
    (c : ι → ℂ) (hc : ∀ y τ, ∏ e ∈ E, f (e y) τ = c y) (τ : ℍ) :
    (∏ y, f y τ) ^ E.card = ∏ y, c y := by
  rw [← Finset.prod_const, ← Finset.prod_congr rfl (fun e _ => Equiv.prod_comp e (f · τ)),
    Finset.prod_comm]
  exact Finset.prod_congr rfl fun y _ => hc y τ

private lemma equivMemFilter {ι : Type} [MulAction SL(2, ℤ) ι] {F : Fintype (Equiv.Perm ι)}
    {D : DecidablePred fun e : Equiv.Perm ι => ∃ g : SL(2, ℤ), ∀ a, g • a = e a} :
    (1 : Equiv.Perm ι) ∈
      @Finset.filter _ (fun e : Equiv.Perm ι => ∃ g : SL(2, ℤ), ∀ a, g • a = e a) D
        (@Finset.univ _ F) :=
  Finset.mem_filter.2 ⟨Finset.mem_univ _, 1, fun a => one_smul _ a⟩

theorem zModEqC_2 (hS : SubringMulActionCondition) (hJImpl : CorollariesCondition) (p : ℕ) [Fact (1 < p)]
    (a b : Fin 2 → ZMod p) (ha : a ≠ 0) (hb : b ≠ 0) (hab : a ≠ b) (hab' : a ≠ -b) :
    ∃ (s : Finset ((Fin 2 → ZMod p) × (Fin 2 → ZMod p))) (k : ℕ) (c : ℂ),
      (a, b) ∈ s ∧ 0 < k ∧ (∀ x ∈ s, x.1 ≠ 0 ∧ x.2 ≠ 0 ∧ x.1 ≠ x.2 ∧ x.1 ≠ -x.2) ∧
      ∀ τ, (∏ x ∈ s, (p : ℂ) ^ 24 * periodPair_9 p x.1 x.2 τ) ^ k = c := by
  have hp : 0 < p := (outInProof p).pos
  let f : OpenRedCarrier p → ℍ → ℂ := fun x τ => (p : ℂ) ^ 24 * periodPair_9 p x.1.1 x.1.2 τ
  have hexpImpl : ∀ x : OpenRedCarrier p, ∃ β : ℕ → ℂ, (∀ n, β n ∈ subringInProof_6 p) ∧
      SummableExpCondition p (2 * p) (f x) β := by
    intro x
    obtain ⟨h₁, h₂, h₃, h₄⟩ := x.2
    obtain ⟨β, -, -, -, hβ, matInProof_7, -⟩ := powerSeriesEqPow p x.1.1 x.1.2 h₁ h₂ h₃ h₄
    exact ⟨fun n => PowerSeries.coeff n β, hβ, matInProof_7.mDiff hp, matInProof_7⟩
  have hPowEqMatrix : ∀ (g : SL(2, ℤ)) x τ, f (g • x) (g • τ) = f x τ := fun g x τ => by
    simp only [f, zModMulVec_3, zModEqPeriodPair_3]
  obtain ⟨H, hH⟩ := hS (subringInProof_6 p) (OpenRedCarrier p) p (2 * p) f hp hexpImpl hPowEqMatrix
  choose c hc using prodEqC _ f _ H hH hJImpl.1 (fun y τ => valueNeZero_151 p y τ)
  obtain ⟨k, realInProof_40, hk⟩ : ∃ k, (∀ τ, (∏ y, f y τ) ^ k = ∏ y, c y) ∧ 0 < k :=
    ⟨_, cardEqProd_3 f _ c hc, Finset.card_pos.2 ⟨1, equivMemFilter (ι := OpenRedCarrier p)⟩⟩
  refine ⟨(Finset.univ : Finset (OpenRedCarrier p)).map (Function.Embedding.subtype _), k, ∏ y, c y,
    Finset.mem_map.2 ⟨⟨(a, b), ha, hb, hab, hab'⟩, Finset.mem_univ _, rfl⟩, hk, ?_, fun τ => ?_⟩
  · intro x hx
    obtain ⟨y, -, rfl⟩ := Finset.mem_map.1 hx
    exact y.2
  · rw [Finset.prod_map]
    exact realInProof_40 τ

end Corollaries.GenElimCondition
