module
public import P.ThetaNullHeights.SymmetricForms.SubmoduleMatrixCondition
public import P.ThetaNullHeights.SymmetricForms.FilterConditionGtInl

@[expose] public section

noncomputable section
namespace Arithmetic.AbelianHeights.ThetaNullHeight.LiftCondition
open MvPolynomial Arithmetic.V.EffectiveForm
open scoped Nat

private theorem bBound_4 {G : ℕ → ℕ} (hG : ValuationCondition G) (b : ℕ) : b ≤ G b :=
  ((Nat.le_add_right b 2).trans (Nat.le_self_pow (by omega) _)).trans (hG.2 b)

private theorem bLePow_6 {G : ℕ → ℕ} (hG : ValuationCondition G) : ∀ n b, b ≤ G^[n] b
  | 0, _ => le_rfl
  | n + 1, b => by
    rw [Function.iterate_succ_apply]
    exact (bBound_4 hG b).trans (bLePow_6 hG n (G b))

private theorem aevalIdentity_202 {σ K : Type} [DecidableEq σ] [CommRing K] (w : σ → K) (l i : σ) :
    aeval w (pderiv l (X i : MvPolynomial σ ℤ)) = if l = i then 1 else 0 := by
  by_cases h : l = i
  · subst h; simp
  · simp [pderiv_X, Pi.single_apply, h, Ne.symm h]

private theorem mvPolynomialIdentity_9 {σ K : Type} [Fintype σ] [DecidableEq σ] [Field K] [CharZero K]
    (D : Derivation ℚ K K) (w : σ → K) (p : MvPolynomial σ ℤ) :
    D (aeval w p) = ∑ l, aeval w (pderiv l p) * D (w l) := by
  induction p using MvPolynomial.induction_on with
  | C a => simp [Derivation.map_intCast]
  | add p q hp hq => simp [map_add, hp, hq, Finset.sum_add_distrib, add_mul]
  | mul_X p i hp =>
    rw [map_mul, aeval_X, Derivation.leibniz, hp, smul_eq_mul, smul_eq_mul]
    simp only [Derivation.leibniz, smul_eq_mul, map_add, map_mul, aeval_X, aevalIdentity_202, add_mul,
      Finset.sum_add_distrib, mul_ite, mul_one, mul_zero, ite_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ,
      if_true, Finset.mul_sum, mul_assoc]

private theorem aevalEqZero_184 {s : ℕ} {E : FieldCharZeroCharZeroQuotData} [DecidableEq E.τ] {ι F : Type} [Fintype ι] [DecidableEq ι]
    [Field F] {w : ι → E.K} {a₀ : ι} {T : E.τ → ι} {aevalEqPolynomial : E.τ → Derivation ℚ E.K E.K} {x : ι → F}
    {v : E.τ → ι → F} (hgen : FilterCondition s E w a₀ T aevalEqPolynomial x v) (t : E.τ) (P : MvPolynomial ι ℤ) (hP : aeval w P = 0) :
    ∑ l, v t l * aeval x (pderiv l P) = 0 := by
  have key := hgen.specialisesGtElim (∑ l, rename Sum.inl (pderiv l P) * X (Sum.inr (t, l))) (by
    simp only [map_sum, map_mul, aeval_rename, aeval_X, Sum.elim_comp_inl, Sum.elim_inr]
    rw [← mvPolynomialIdentity_9, hP, map_zero])
  simp only [map_sum, map_mul, aeval_rename, aeval_X, Sum.elim_comp_inl, Sum.elim_inr] at key
  rw [← key]
  exact Finset.sum_congr rfl fun l _ => mul_comm _ _

private theorem valueEqZero_1256 {s : ℕ} {E : FieldCharZeroCharZeroQuotData} [DecidableEq E.τ] {ι F : Type} [Fintype ι] [Field F]
    {w : ι → E.K} {a₀ : ι} {T : E.τ → ι} {aevalEqPolynomial : E.τ → Derivation ℚ E.K E.K} {x : ι → F} {v : E.τ → ι → F}
    (hgen : FilterCondition s E w a₀ T aevalEqPolynomial x v) (t : E.τ) : v t a₀ = 0 := by
  have key := hgen.specialisesGtElim (X (Sum.inr (t, a₀))) (by
    rw [aeval_X, Sum.elim_inr, hgen.one, Derivation.map_one_eq_zero])
  rwa [aeval_X, Sum.elim_inr] at key

private theorem freeDualEq {s : ℕ} {E : FieldCharZeroCharZeroQuotData} [DecidableEq E.τ] {ι F : Type} [Fintype ι] [Field F]
    {w : ι → E.K} {a₀ : ι} {T : E.τ → ι} {aevalEqPolynomial : E.τ → Derivation ℚ E.K E.K} {x : ι → F} {v : E.τ → ι → F}
    (hgen : FilterCondition s E w a₀ T aevalEqPolynomial x v) (t t' : E.τ) : v t (T t') = if t = t' then 1 else 0 := by
  have hy : w (T t') = E.y t' := congrFun hgen.free t'
  have hd := hgen.dual t t'
  rw [← hy] at hd
  by_cases h : t = t'
  · rw [if_pos h] at hd ⊢
    have key := hgen.specialisesGtElim (X (Sum.inr (t, T t')) - 1) (by
      rw [map_sub, aeval_X, Sum.elim_inr, map_one, hd, sub_self])
    rwa [map_sub, aeval_X, Sum.elim_inr, map_one, sub_eq_zero] at key
  · rw [if_neg h] at hd ⊢
    have key := hgen.specialisesGtElim (X (Sum.inr (t, T t'))) (by rw [aeval_X, Sum.elim_inr, hd])
    rwa [aeval_X, Sum.elim_inr] at key

private theorem aevalEqZero_190 {ι K : Type} [Field K] [CharZero K] {s : ℕ} {I : Ideal (MvPolynomial ι ℤ)}
    {f : Fin s → MvPolynomial ι ℤ} (hspanImpl : ∀ F ∈ I, ∃ a : ℕ, s ! ^ a • F ∈ Ideal.span (Set.range f))
    {w : ι → K} (rEqZero : ∀ j, aeval w (f j) = 0) : ∀ P ∈ I, aeval w P = 0 := by
  have hkerImpl : Ideal.span (Set.range f) ≤ RingHom.ker (aeval w : MvPolynomial ι ℤ →ₐ[ℤ] K) :=
    Ideal.span_le.mpr (by rintro _ ⟨j, rfl⟩; exact RingHom.mem_ker.mpr (rEqZero j))
  intro P hP
  obtain ⟨a, ha⟩ := hspanImpl P hP
  have h0 := RingHom.mem_ker.mp (hkerImpl ha)
  rw [map_nsmul, nsmul_eq_mul] at h0
  exact (mul_eq_zero.mp h0).resolve_left (Nat.cast_ne_zero.mpr (pow_ne_zero _ (Nat.factorial_ne_zero s)))

public theorem specialisesInl : ValuationConditionConeCondition := by
  intro G hG hT s e g 𝒞 𝓗 E _ F _ _ w a₀ T aevalEqPolynomial x v E₀ f₀ hS constantZeroNumberField hgen hx hD hW
  have valuationCondition_92 : SizeCalculus.MvPolynomialAlgOfSizeCondition G := hT.1.1.2.2.2.2.2.2.2.2.1
  have hspImpl : Specialises w x := by
    have h := specialisesInProof_4 Sum.inl hgen.specialisesGtElim
    rwa [Sum.elim_comp_inl, Sum.elim_comp_inl] at h
  have hNeInProof : ∀ p : MvPolynomial (𝒞.θ ⊕ 𝒞.η) ℤ, aeval x p ≠ 0 → aeval w p ≠ 0 := fun p hp h => hp (hspImpl p h)
  obtain ⟨f, hf, hspanImpl⟩ := hS.generated
  by_cases rEqZero : ∃ j, aeval w (f j) ≠ 0
  · left
    obtain ⟨j, hj⟩ := rEqZero
    obtain ⟨H, hH0, boundedDegree_138, cardFinset⟩ := valuationCondition_92 E e (𝒞.θ ⊕ 𝒞.η) w (Sum.inl ∘ T) (f j) hgen.free
      (fun l => hgen.evalEqZero_3.2.2 l) (boundedDegree constantZeroNumberField (hf j).2) hj
    have hle : G e ≤ G^[9] e := by
      rw [Function.iterate_succ_apply]
      exact bLePow_6 hG 8 (G e)
    exact ⟨H, hH0, boundedDegree hle boundedDegree_138, cardFinset F x hspImpl (hx.1 _ (hf j).1)⟩
  · have hI := aevalEqZero_190 hspanImpl (w := w) (fun j => not_not.mp fun h => rEqZero ⟨j, h⟩)
    refine Or.inr ⟨⟨hI, ?_⟩, hNeInProof _ hD, hNeInProof _ hW, fun t => ⟨fun P hP => aevalEqZero_184 hgen t P (hI P hP),
      valueEqZero_1256 hgen t, fun t' => freeDualEq hgen t t'⟩⟩
    obtain ⟨α, hα⟩ := hx.2
    exact ⟨α, (hNeInProof _ hα.ne_zero).isUnit⟩

end Arithmetic.AbelianHeights.ThetaNullHeight.LiftCondition
