module
public import P.EffectiveFunctionFields.PrimitiveElementModels.LiftCondition3Cone

@[expose] public section

noncomputable section

namespace Arithmetic.AbelianHeights.ThetaNullHeight.LiftCondition_3

open MvPolynomial Arithmetic.V.EffectiveForm

def clear {σ : Type} {m : ℕ} (f : MvPolynomial σ ℤ) (p : σ → Polynomial (MvPolynomial (Fin m) ℤ))
    (Δ : MvPolynomial (Fin m) ℤ) (d : ℕ) : Polynomial (MvPolynomial (Fin m) ℤ) :=
  ∑ a ∈ f.support, ((f.coeff a : ℤ) : Polynomial (MvPolynomial (Fin m) ℤ)) * (∏ i ∈ a.support, p i ^ a i) *
    Polynomial.C Δ ^ (d - a.sum fun _ e => e)

def polynomialMvPolynomial_68 {m : ℕ} (Q g : Polynomial (MvPolynomial (Fin m) ℤ)) (Δ : MvPolynomial (Fin m) ℤ) (d : ℕ) :
    Polynomial (MvPolynomial (Fin m) ℤ) :=
  ∑ i ∈ Finset.range (Q.natDegree + 1), Polynomial.C (Q.coeff i) * g ^ i * Polynomial.C Δ ^ (d - i)

section Clear
variable {S : Type} [CommRing S] {m : ℕ}

theorem clearEqAeval {σ : Type} (f : MvPolynomial σ ℤ) (p : σ → Polynomial (MvPolynomial (Fin m) ℤ))
    (Δ : MvPolynomial (Fin m) ℤ) {d : ℕ} (hd : f.totalDegree ≤ d) (ψ : MvPolynomial (Fin m) ℤ →+* S) (y : S)
    (D : Sˣ) (hD : ψ Δ = D) :
    (clear f p Δ d).eval₂ ψ y = D ^ d * aeval (fun i => (D⁻¹ : Sˣ).1 * (p i).eval₂ ψ y) f := by
  rw [clear, Polynomial.eval₂_finset_sum, aeval_def, eval₂_eq, Finset.mul_sum]
  refine Finset.sum_congr rfl fun a ha => ?_
  have hk : (a.sum fun _ e => e) ≤ d := (le_totalDegree ha).trans hd
  obtain ⟨e, he⟩ := Nat.exists_eq_add_of_le hk
  have hu : ((D : S) * (D⁻¹ : Sˣ).1) ^ (a.sum fun _ e => e) = 1 := by rw [Units.mul_inv, one_pow]
  have hc : ∀ c : ℤ, (c : Polynomial (MvPolynomial (Fin m) ℤ)).eval₂ ψ y = c := fun c => by
    rw [← Polynomial.coe_eval₂RingHom, map_intCast]
  simp only [Polynomial.eval₂_mul, hc, Polynomial.eval₂_finset_prod, Polynomial.eval₂_pow,
    Polynomial.eval₂_C, hD, mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, algebraMap_int_eq,
    eq_intCast]
  rw [he, Nat.add_sub_cancel_left, pow_add]
  change _ = _ * (_ * ((D⁻¹ : Sˣ).1 ^ (a.sum fun _ e => e) * _))
  linear_combination (-((f.coeff a : S) * (∏ i ∈ a.support, (p i).eval₂ ψ y ^ a i) * (D : S) ^ e)) * hu

theorem evalIdentity_302 (Q g : Polynomial (MvPolynomial (Fin m) ℤ)) (Δ : MvPolynomial (Fin m) ℤ) {d : ℕ}
    (hd : Q.natDegree ≤ d) (ψ : MvPolynomial (Fin m) ℤ →+* S) (y : S) (D : Sˣ) (hD : ψ Δ = D) :
    (polynomialMvPolynomial_68 Q g Δ d).eval₂ ψ y = D ^ d * Q.eval₂ ψ ((D⁻¹ : Sˣ).1 * g.eval₂ ψ y) := by
  rw [polynomialMvPolynomial_68, Polynomial.eval₂_finset_sum, Polynomial.eval₂_eq_sum_range, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i hi => ?_
  have hk : i ≤ d := (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)).trans hd
  obtain ⟨e, he⟩ := Nat.exists_eq_add_of_le hk
  have hu : ((D : S) * (D⁻¹ : Sˣ).1) ^ i = 1 := by rw [Units.mul_inv, one_pow]
  simp only [Polynomial.eval₂_mul, Polynomial.eval₂_pow, Polynomial.eval₂_C, hD]
  rw [he, Nat.add_sub_cancel_left, pow_add, mul_pow]
  linear_combination (-(ψ (Q.coeff i) * g.eval₂ ψ y ^ i * (D : S) ^ e)) * hu

end Clear

theorem evalIdentity_351 {ι α β : Type} {m : ℕ} {S : Type} [CommRing S] (ρ : ℕ) (θ : α → ι) (u : β → ι)
    (p : Option ι → Polynomial (MvPolynomial (Fin m) ℤ)) (ψ : MvPolynomial (Fin m) ℤ →+* S) (y : S)
    (q : β × α × α) : (isHomogeneousEqEval_2 ρ θ u p q).eval₂ ψ y = isHomogeneousEqEval_2 ρ θ u (fun o => (p o).eval₂ ψ y) q := by
  simp [isHomogeneousEqEval_2, Polynomial.eval₂_mul, Polynomial.eval₂_pow]

theorem mulEqPow_78 {ι α β : Type} {S : Type} [CommRing S] (ρ : ℕ) (θ : α → ι) (u : β → ι) (c : S)
    (x : Option ι → S) (q : β × α × α) : isHomogeneousEqEval_2 ρ θ u (fun o => c * x o) q = c ^ (ρ + 3) * isHomogeneousEqEval_2 ρ θ u x q := by
  simp only [isHomogeneousEqEval_2]; ring

section Model
variable {ι α β γ K L : Type} [Fintype α] [Fintype β] [Field K] [CharZero K] [Field L] [CharZero L] [Algebra K L]
  {s ρ n : ℕ} {w : ι → K} {θ : α → ι} {u : β → ι} {v : γ → ι} {T : L}

theorem boundedDegree {σ : Type} {g g' : ℕ} {P : MvPolynomial σ ℤ} (h : Bounded g P) (hg : g ≤ g') : Bounded g' P :=
  ⟨h.1.trans hg, h.2.trans (Nat.pow_le_pow_right (by norm_num) hg)⟩

theorem boundedDegree_7 {σ : Type} {g g' : ℕ} {P : Polynomial (MvPolynomial σ ℤ)} (h : NatDegreeBoundedDegreeCondition g P)
    (hg : g ≤ g') : NatDegreeBoundedDegreeCondition g' P :=
  ⟨h.1.trans hg, fun k => boundedDegree (h.2 k) hg⟩

theorem ModelInProof.aevalNeZero_44 (M : ModelInProof s ρ w θ u v T n) : aeval (formsImpl M.ℓ ρ θ u (encodeBound T w)) M.Δ ≠ 0 := by
  intro h0
  apply M.ne_zero.2.2.1
  apply MvPolynomial.map_injective (Int.castRingHom ℚ) Int.cast_injective
  rw [map_zero]
  apply M.indep
  rw [map_zero, ← algebraMap_int_eq, MvPolynomial.aeval_map_algebraMap, h0]

theorem ModelInProof.evalEqZero_152 (M : ModelInProof s ρ w θ u v T n) {P : Polynomial (MvPolynomial (Fin (n + 2)) ℤ)}
    (hP : P.eval₂ (aeval (formsImpl M.ℓ ρ θ u (encodeBound T w))).toRingHom M.y = 0) {S : Type} [CommRing S]
    (t : Fin (n + 2) → S) (y : S) (hF : M.F.eval₂ (aeval t).toRingHom y = 0) :
    P.eval₂ (aeval t).toRingHom y = 0 := by
  obtain ⟨Q, rfl⟩ := (M.minimal P).1 hP
  rw [Polynomial.eval₂_mul, hF, zero_mul]

theorem polynomialEqC {S : Type} [CommRing S] {m : ℕ} (ψ : MvPolynomial (Fin m) ℤ →+* S) (y : S) (c : ℤ) :
    (c : Polynomial (MvPolynomial (Fin m) ℤ)).eval₂ ψ y = c := by
  rw [← Polynomial.coe_eval₂RingHom, map_intCast]

theorem ModelInProof.idealUnits (M : ModelInProof s ρ w θ u v T n)
    (hΔ : M.Δ.coeff (Finsupp.single 0 M.Δ.totalDegree) ≠ 0) {s₁ s' : ℕ} (c : SpacePtsConditionCondition s₁ M) (hs : s ≤ s') (hs₁ : s₁ ≤ s') :
    Nonempty (PolynomialMvPolynomialNumRelData s' ρ w θ u v n) := by
  classical
  let idealInProof_7 : Lˣ := Units.mk0 _ M.aevalNeZero_44
  have hDL : (aeval (formsImpl M.ℓ ρ θ u (encodeBound T w))).toRingHom M.Δ = idealInProof_7 := rfl
  have hinv : ∀ a : L, (idealInProof_7⁻¹ : Lˣ).1 * (aeval (formsImpl M.ℓ ρ θ u (encodeBound T w)) M.Δ * a) = a := fun a => by
    rw [Units.val_inv_eq_inv_val, Units.val_mk0, inv_mul_cancel_left₀ M.aevalNeZero_44]
  have hdivImpl : ∀ a : L, (idealInProof_7⁻¹ : Lˣ).1 * a = a / aeval (formsImpl M.ℓ ρ θ u (encodeBound T w)) M.Δ := fun a => by
    rw [Units.val_inv_eq_inv_val, Units.val_mk0, div_eq_inv_mul]
  have hnum : ∀ o, (idealInProof_7⁻¹ : Lˣ).1 * (M.num o).eval₂ (aeval (formsImpl M.ℓ ρ θ u (encodeBound T w))).toRingHom M.y = encodeBound T w o := fun o => by
    rw [M.ackBoundEqSum, hinv]
  obtain ⟨hs1, hF, hSupportedEqSubalgebra, hPreIdentity, hℓ, hoff, -, -, -, -⟩ := M.size
  refine ⟨{
    wt := M.wt
    F := M.F
    Δ := M.Δ
    num := M.num
    ℓ := M.ℓ
    lead := M.lead
    N := M.N
    rangeEqTop := M.rangeEqTop
    eqn := M.eqn
    base := M.base
    product := M.product
    rel := c.rel
    res := c.res
    off := M.off
    size := ⟨hs1.trans hs, boundedDegree_7 hF hs, boundedDegree hSupportedEqSubalgebra hs, fun o => boundedDegree_7 (hPreIdentity o) hs,
      fun j q => (hℓ j q).trans hs, boundedDegree c.size hs₁, boundedDegree hoff hs⟩
    ne_zero := ⟨M.ne_zero.1, M.ne_zero.2.1, hΔ, c.ne_zero, M.ne_zero.2.2.2⟩
    monic := M.monic
    homogeneous := M.homogeneous
    separable := M.separable
    point := ?_
    smooth := c.smooth
    gEqInl := M.gEqInl }⟩
  obtain ⟨i, j, a, k, ha⟩ := M.unit
  refine ⟨i, j, fun S _ t y D hD hMvPolynomialEqZero_3 => ?_⟩
  intro x z
  have hDS : (aeval t).toRingHom M.Δ = D := hD
  have hu : (D : S) * (D⁻¹ : Sˣ).1 = 1 := Units.mul_inv D
  have hX : ∀ jjImpl, (aeval t).toRingHom (X jjImpl : MvPolynomial (Fin (n + 2)) ℤ) = t jjImpl := fun jjImpl => aeval_X t jjImpl
  have derivInProof_3 : ∀ jjImpl, (aeval (formsImpl M.ℓ ρ θ u (encodeBound T w))).toRingHom (X jjImpl : MvPolynomial (Fin (n + 2)) ℤ) = formsImpl M.ℓ ρ θ u (encodeBound T w) jjImpl := fun jjImpl => aeval_X _ jjImpl
  have hBaseChangeEqAlgebraMap : (aeval (formsImpl M.ℓ ρ θ u (encodeBound T w))).toRingHom M.Δ = aeval (formsImpl M.ℓ ρ θ u (encodeBound T w)) M.Δ := rfl
  have tr : ∀ P : Polynomial (MvPolynomial (Fin (n + 2)) ℤ), P.eval₂ (aeval (formsImpl M.ℓ ρ θ u (encodeBound T w))).toRingHom M.y = 0 →
      P.eval₂ (aeval t).toRingHom y = 0 := fun P hP => M.evalEqZero_152 hP t y hMvPolynomialEqZero_3
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro f hf
    have hL := clearEqAeval f (fun i => M.num (some i)) M.Δ le_rfl (aeval (formsImpl M.ℓ ρ θ u (encodeBound T w))).toRingHom M.y idealInProof_7 hDL
    have hx : (fun i => (idealInProof_7⁻¹ : Lˣ).1 * (M.num (some i)).eval₂ (aeval (formsImpl M.ℓ ρ θ u (encodeBound T w))).toRingHom M.y) =
        algebraMap K L ∘ w := funext fun i => hnum _
    rw [hx, MvPolynomial.aeval_algebraMap_apply, hf, map_zero, mul_zero] at hL
    have hS := clearEqAeval f (fun i => M.num (some i)) M.Δ le_rfl (aeval t).toRingHom y D hDS
    rw [tr _ hL] at hS
    exact ((D.isUnit.pow _).mul_right_eq_zero).mp hS.symm
  · have hL : (a * M.num none * M.num (some (u i)) * M.num (some (v j)) -
        Polynomial.C M.Δ ^ (k + 3)).eval₂ (aeval (formsImpl M.ℓ ρ θ u (encodeBound T w))).toRingHom M.y = 0 := by
      simp only [Polynomial.eval₂_sub, Polynomial.eval₂_mul, Polynomial.eval₂_pow, Polynomial.eval₂_C, M.ackBoundEqSum, hBaseChangeEqAlgebraMap]
      linear_combination (aeval (formsImpl M.ℓ ρ θ u (encodeBound T w)) M.Δ) ^ 3 * ha
    have hS := tr _ hL
    simp only [Polynomial.eval₂_sub, Polynomial.eval₂_mul, Polynomial.eval₂_pow, Polynomial.eval₂_C, hDS] at hS
    have hu' : ((D : S) * (D⁻¹ : Sˣ).1) ^ (k + 3) = 1 := by rw [hu, one_pow]
    have h1 : x none * x (some (u i)) * x (some (v j)) * (a.eval₂ (aeval t).toRingHom y * (D⁻¹ : Sˣ).1 ^ k) = 1 := by
      simp only [x]
      linear_combination (D⁻¹ : Sˣ).1 ^ (k + 3) * hS + hu'
    exact ⟨⟨_, _, h1, by rw [mul_comm]; exact h1⟩, rfl⟩
  · intro jjImpl
    have hL : ((∑ q, ((M.ℓ jjImpl q : ℤ) : Polynomial (MvPolynomial (Fin (n + 2)) ℤ)) * isHomogeneousEqEval_2 ρ θ u M.num q) -
        Polynomial.C (M.Δ ^ (ρ + 3) * X jjImpl)).eval₂ (aeval (formsImpl M.ℓ ρ θ u (encodeBound T w))).toRingHom M.y = 0 := by
      simp only [Polynomial.eval₂_sub, Polynomial.eval₂_finset_sum, Polynomial.eval₂_mul, polynomialEqC,
        Polynomial.eval₂_C, evalIdentity_351, M.ackBoundEqSum, mulEqPow_78]
      simp only [map_mul, map_pow, hBaseChangeEqAlgebraMap, derivInProof_3]
      simp only [formsImpl]
      rw [sub_eq_zero, Finset.mul_sum]
      exact Finset.sum_congr rfl fun q _ => by ring
    have hS := tr _ hL
    simp only [Polynomial.eval₂_sub, Polynomial.eval₂_finset_sum, Polynomial.eval₂_mul, polynomialEqC,
      Polynomial.eval₂_C, Polynomial.eval₂_pow, evalIdentity_351, map_mul, map_pow, hDS, hX] at hS
    have hsum : (∑ q, (M.ℓ jjImpl q : S) * isHomogeneousEqEval_2 ρ θ u x q) = (D⁻¹ : Sˣ).1 ^ (ρ + 3) *
        ∑ q, (M.ℓ jjImpl q : S) * isHomogeneousEqEval_2 ρ θ u (fun o => (M.num o).eval₂ (aeval t).toRingHom y) q := by
      simp only [x, mulEqPow_78, Finset.mul_sum]
      exact Finset.sum_congr rfl fun q _ => by ring
    have h2 : (∑ q, (M.ℓ jjImpl q : S) * isHomogeneousEqEval_2 ρ θ u (fun o => (M.num o).eval₂ (aeval t).toRingHom y) q) =
        (D : S) ^ (ρ + 3) * t jjImpl := sub_eq_zero.mp hS
    rw [hsum, h2, ← mul_assoc, ← mul_pow, mul_comm ((D⁻¹ : Sˣ).1), hu, one_pow, one_mul]
  · funext jjImpl
    have hL : (M.rangeEqTop (M.base jjImpl) - Polynomial.C (M.Δ * X jjImpl)).eval₂ (aeval (formsImpl M.ℓ ρ θ u (encodeBound T w))).toRingHom M.y = 0 := by
      rw [Polynomial.eval₂_sub, M.hBaseIdentity.1 jjImpl, Polynomial.eval₂_C]
      simp only [map_mul, hBaseChangeEqAlgebraMap, derivInProof_3, sub_self]
    have hS := tr _ hL
    simp only [Polynomial.eval₂_sub, Polynomial.eval₂_mul, Polynomial.eval₂_C, map_mul, hDS, hX] at hS
    show (D⁻¹ : Sˣ).1 * _ = t jjImpl
    linear_combination (D⁻¹ : Sˣ).1 * hS + t jjImpl * hu
  · intro q
    have hL : (Polynomial.C (M.Δ ^ (ρ + 2)) * M.rangeEqTop (M.product q) -
        (M.lead : Polynomial (MvPolynomial (Fin (n + 2)) ℤ)) * isHomogeneousEqEval_2 ρ θ u M.num q).eval₂
          (aeval (formsImpl M.ℓ ρ θ u (encodeBound T w))).toRingHom M.y = 0 := by
      simp only [Polynomial.eval₂_sub, Polynomial.eval₂_mul, Polynomial.eval₂_C, M.hBaseIdentity.2 q,
        Polynomial.eval₂_natCast, evalIdentity_351, M.ackBoundEqSum, mulEqPow_78]
      simp only [map_pow, hBaseChangeEqAlgebraMap]
      ring
    have hS := tr _ hL
    simp only [Polynomial.eval₂_sub, Polynomial.eval₂_mul, Polynomial.eval₂_C, Polynomial.eval₂_natCast,
      Polynomial.eval₂_pow, evalIdentity_351, map_pow, hDS] at hS
    have hu' : ((D⁻¹ : Sˣ).1 * (D : S)) ^ (ρ + 2) = 1 := by rw [Units.inv_mul, one_pow]
    simp only [z, x, mulEqPow_78]
    linear_combination (-((D⁻¹ : Sˣ).1 * (M.rangeEqTop (M.product q)).eval₂ (aeval t).toRingHom y)) * hu' +
      (D⁻¹ : Sˣ).1 ^ (ρ + 3) * hS
  · intro r
    have hL := clearEqAeval (c.rel r) M.rangeEqTop M.Δ le_rfl (aeval (formsImpl M.ℓ ρ θ u (encodeBound T w))).toRingHom M.y idealInProof_7 hDL
    have hvImpl : (fun k => (idealInProof_7⁻¹ : Lˣ).1 * (M.rangeEqTop k).eval₂ (aeval (formsImpl M.ℓ ρ θ u (encodeBound T w))).toRingHom M.y) = M.valueImpl :=
      funext fun k => hdivImpl _
    rw [hvImpl, c.evalEqZero_6 r, mul_zero] at hL
    have hS := clearEqAeval (c.rel r) M.rangeEqTop M.Δ le_rfl (aeval t).toRingHom y D hDS
    rw [tr _ hL] at hS
    exact ((D.isUnit.pow _).mul_right_eq_zero).mp hS.symm
  · intro kkImpl
    have hL := evalIdentity_302 (M.eqn kkImpl) (M.rangeEqTop kkImpl) M.Δ le_rfl (aeval (formsImpl M.ℓ ρ θ u (encodeBound T w))).toRingHom M.y idealInProof_7 hDL
    rw [hdivImpl, M.hEqnMembership kkImpl, mul_zero] at hL
    have hS := evalIdentity_302 (M.eqn kkImpl) (M.rangeEqTop kkImpl) M.Δ le_rfl (aeval t).toRingHom y D hDS
    rw [tr _ hL] at hS
    exact ((D.isUnit.pow _).mul_right_eq_zero).mp hS.symm

theorem famInProof_5 {E : FieldCharZeroCharZeroQuotData} {ι : Type} [Fintype ι] {w : ι → E.K} {g g' : ℕ} (h : E.FamImpl g w) (hg : g ≤ g') :
    E.FamImpl g' w := by
  refine ⟨h.1.trans hg, h.2.1.trans hg, fun l => ?_⟩
  obtain ⟨H, hH, hb, hz⟩ := h.2.2 l
  exact ⟨H, hH, boundedDegree hb hg, hz⟩

theorem hcardValuationCondition_2 (cone : ArithmeticAbelianHeightsCondition_55) (model : ValuationConditionArithmetic) (shape : ValuationConditionCharZeroCondition)
    (cert : CardConditionCondition) : LiftCondition_3 := by
  intro hx'UInProof_2 G G' hJImpl hT E s ρ ι α β γ _ _ _ _ w θ u v T finInfLeD hcard hy ha hu hvImpl
  have hG : ValuationCondition G := hJImpl.1
  obtain ⟨L, _, _, _, X, n, hX, ⟨C⟩⟩ := cone G hG hT E s ρ ι α β w θ u T finInfLeD hcard hy ha hu
  have hs₀ : s ≤ G^[99 ^ 2] s := hG.bLePow _ _
  obtain ⟨M⟩ := model G hG hT E (G^[99 ^ 2] s) ρ n ι α β γ L w θ u v X (famInProof_5 finInfLeD hs₀)
    (hcard.trans hs₀) hu hvImpl hX C
  obtain ⟨M', hshapeImpl⟩ := shape G hG _ ρ n ι α β γ E.K L w θ u v X M
  obtain ⟨c⟩ := cert hx'UInProof_2 G hG hT _ ρ n ι α β γ E.K L w θ u v X M' hshapeImpl
  have hb : ∀ m ≤ 4 * 99 ^ 2, G^[m] s ≤ G' s := fun m hm =>
    (hG.powLeSize hm le_rfl).trans ((hG.powLeJump_2 (le_trans (by norm_num)
      ((hG.powBoundInProof_54 s).trans (hG.powLeSize (by norm_num) le_rfl)))).trans (by simpa using hJImpl.2 s))
  have h4 : G^[99 ^ 2] (G^[99 ^ 2] (G^[99 ^ 2] (G^[99 ^ 2] s))) = G^[4 * 99 ^ 2] s := by
    rw [← Function.iterate_add_apply, ← Function.iterate_add_apply, ← Function.iterate_add_apply]
    ring_nf
  have h3 : G^[99 ^ 2] (G^[99 ^ 2] (G^[99 ^ 2] s)) = G^[3 * 99 ^ 2] s := by
    rw [← Function.iterate_add_apply, ← Function.iterate_add_apply]
    ring_nf
  exact ⟨n, M'.idealUnits hshapeImpl c (h3.trans_le (hb _ (by norm_num))) (h4.trans_le (hb _ le_rfl))⟩

end Model

end Arithmetic.AbelianHeights.ThetaNullHeight.LiftCondition_3
