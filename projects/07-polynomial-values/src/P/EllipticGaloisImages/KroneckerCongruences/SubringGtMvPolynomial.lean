module
public import P.EllipticGaloisImages.KroneckerCongruences.MvPolynomialIdentity
public import P.EllipticGaloisImages.KroneckerCongruences.MatrixEqPolynomial
public import P.EllipticGaloisImages.KroneckerCongruences.MatrixEqPolynomial2
public import P.EllipticGaloisImages.KroneckerCongruences.MvPolynomialIdentity2
public import P.EllipticGaloisImages.KroneckerCongruences.AddSubgroupGtOfComplex
public import P.EllipticGaloisImages.KroneckerCongruences.CoeffCondition8Mul

@[expose] public section
namespace Corollaries

open UpperHalfPlane MvPolynomial

private theorem mvPolynomialIdentity_205 {ι : Type*} (a : MvPolynomial ι ℂ) :
    (MvPolynomial.optionEquivLeft ℂ ι).symm (Polynomial.C a) = MvPolynomial.rename some a := by
  induction a using MvPolynomial.induction_on with
  | C x => simp [MvPolynomial.optionEquivLeft_symm_C_C]
  | add a b ha hb => rw [Polynomial.C_add, map_add, map_add, ha, hb]
  | mul_X a i ha =>
    rw [Polynomial.C_mul, map_mul, map_mul, ha, MvPolynomial.optionEquivLeft_symm_C_X,
      MvPolynomial.rename_X]

private theorem mvPolynomialEqSupport_11 {ι κ : Type*} (Q : Polynomial (MvPolynomial κ ℤ))
    (φ : MvPolynomial κ ℤ →+* MvPolynomial ι ℂ) :
    (MvPolynomial.optionEquivLeft ℂ ι).symm (Q.map φ) =
      ∑ n ∈ Q.support, MvPolynomial.rename some (φ (Q.coeff n)) * MvPolynomial.X none ^ n := by
  conv_lhs => rw [Q.as_sum_support_C_mul_X_pow]
  simp only [Polynomial.map_sum, Polynomial.map_mul, Polynomial.map_C, Polynomial.map_pow,
    Polynomial.map_X, map_sum, map_mul, map_pow, mvPolynomialIdentity_205,
    MvPolynomial.optionEquivLeft_symm_X]


theorem subringGtMvPolynomial_2 {ι : Type*} (p l : ℕ) [Fact p.Prime] (hl : l.Prime)
    {σ : ℂ ≃+* ℂ} (hσ : σ (zModStdAddChar p) = zModStdAddChar p ^ l) (s : Finset ι) {A : ℕ}
    {F H : ι → ℍ → ℂ} {c : ι → ℕ → ℂ} (hc : ∀ i ∈ s, ∀ n, c i n ∈ subringInProof_6 p)
    (hF : ∀ i ∈ s, SummableExpCondition p (l * A) (F i) (c i))
    (hH : ∀ i ∈ s, SummableExpCondition p (l * A) (H i) fun n => σ (c i n)) :
    CoeffCondition_8 p (addSubgroupInProof_11 (subringInProof_6 p) l) fun τ =>
      ∏ j : Fin l, (MvPolynomial.X none - ∑ i ∈ s, MvPolynomial.X (some i) *
          MvPolynomial.C (F i (ofComplex (((τ : ℂ) + p * (j : ℕ)) / l)))) -
        (MvPolynomial.X none ^ l -
          ∑ i ∈ s, MvPolynomial.X (some i) ^ l * MvPolynomial.C (H i τ)) := by
  classical
  have hp : 0 < p := (Fact.out : p.Prime).pos
  have hAlgebraMapNeZero : 0 < l := hl.pos
  have hR : ∀ x ∈ subringInProof_6 p, ∀ y ∈ (subringInProof_6 p).toAddSubgroup,
      x * y ∈ (subringInProof_6 p).toAddSubgroup := fun x hx y hy => (subringInProof_6 p).mul_mem hx hy
  have hM : ∀ x ∈ subringInProof_6 p, ∀ y ∈ addSubgroupInProof_11 (subringInProof_6 p) l,
      x * y ∈ addSubgroupInProof_11 (subringInProof_6 p) l := fun x hx y hy => mulMembership_12 hx hy
  obtain ⟨Q, hQ⟩ := matrixEqPolynomial l hl
  obtain ⟨Φ, hΦ⟩ := mvPolynomialIdentity_167 l hl s
  obtain ⟨g, hg⟩ : ∃ g : ι → ℕ → ℍ → ℂ,
      ∀ i r, g i r = if i ∈ s then periodicQParam_2 p A l r (c i) else 0 := ⟨_, fun _ _ => rfl⟩
  have hgs : ∀ i ∈ s, ∀ r, g i r = periodicQParam_2 p A l r (c i) := fun i hi r => by simp [hg, hi]
  have hgx : ∀ i r, CorollariesCondition_10 p (subringInProof_6 p).toAddSubgroup (g i r) := by
    intro i r
    by_cases hi : i ∈ s
    · rw [hgs i hi]
      exact ⟨A, fun n => c i (l * n + r), fun n => hc i hi _,
        periodicQParamGtAdd hp hAlgebraMapNeZero (hF i hi) r⟩
    · simp only [hg, hi, ↓reduceIte]
      exact CorollariesCondition_10.const (zero_mem _)
  obtain ⟨G, hG⟩ : ∃ G : ℍ → Fin l → MvPolynomial ι ℂ,
      ∀ τ r, G τ r = ∑ i ∈ s, MvPolynomial.X i * MvPolynomial.C (g i r τ) := ⟨_, fun _ _ => rfl⟩
  obtain ⟨Ψ, hΨ⟩ : ∃ Ψ : ℍ → Fin l → MvPolynomial ι ℂ, ∀ τ r, Ψ τ r =
      MvPolynomial.eval₂ (Int.castRingHom _)
        (fun i => MvPolynomial.X i * MvPolynomial.C (g i r τ)) Φ :=
    ⟨_, fun _ _ => rfl⟩
  obtain ⟨E, hE⟩ : ∃ E : ι → ℍ → ℂ, ∀ i τ, E i τ =
      ∑ r : Fin l, Function.Periodic.qParam p τ ^ (r : ℕ) *
        (g i r τ ^ l - periodicQParam_2 p A l r (fun n => σ (c i n)) (ofComplexInProof l none τ)) :=
    ⟨_, fun _ _ => rfl⟩
  have hEvalNeZero : ∀ r, CoeffCondition_8 p (subringInProof_6 p).toAddSubgroup fun τ => G τ r := by
    intro r
    simp only [hG]
    exact CoeffCondition_8.mprInProof s fun i _ =>
      CoeffCondition_8.mul hp hR (toAddSubgroupGtMvPolynomial i) (mvPolynomialGt_6 (hgx i r))
  have evalDerivative_2 : CoeffCondition_8 p (subringInProof_6 p).toAddSubgroup fun τ =>
      (MvPolynomial.C (Function.Periodic.qParam p τ) : MvPolynomial ι ℂ) :=
    mvPolynomialGt_6 (toAddSubgroupGtPeriodic _)
  have hW1Impl : CoeffCondition_8 p (subringInProof_6 p).toAddSubgroup fun τ =>
      ∑ n ∈ Q.support, MvPolynomial.rename some (MvPolynomial.eval₂ (Int.castRingHom _)
        (fun k => Option.elim k (MvPolynomial.C (Function.Periodic.qParam p τ)) (G τ))
        (Q.coeff n)) *
        MvPolynomial.X none ^ n := by
    refine CoeffCondition_8.mprInProof _ fun n _ => CoeffCondition_8.mul hp hR ?_
      (CoeffCondition_8.pow hp (toAddSubgroupGtMvPolynomial none) n)
    refine CoeffCondition_8.rename (Option.some_injective _) (CoeffCondition_8.eval₂ hp (Q.coeff n)
      (h := fun k τ => Option.elim k (MvPolynomial.C (Function.Periodic.qParam p τ)) (G τ)) ?_)
    rintro (_ | r)
    · exact evalDerivative_2
    · exact hEvalNeZero r
  have hW2Impl : CoeffCondition_8 p (subringInProof_6 p).toAddSubgroup fun τ =>
      MvPolynomial.rename some (∑ r : Fin l,
        MvPolynomial.C (Function.Periodic.qParam p τ) ^ (r : ℕ) * Ψ τ r) := by
    refine CoeffCondition_8.rename (Option.some_injective _) (CoeffCondition_8.mprInProof _ fun r _ =>
      CoeffCondition_8.mul hp hR (CoeffCondition_8.pow hp evalDerivative_2 r) ?_)
    simp only [hΨ]
    exact CoeffCondition_8.eval₂ hp Φ fun i =>
      CoeffCondition_8.mul hp hR (toAddSubgroupGtMvPolynomial i) (mvPolynomialGt_6 (hgx i r))
  have hEx : ∀ i ∈ s, CorollariesCondition_10 p (addSubgroupInProof_11 (subringInProof_6 p) l) (E i) := by
    intro i hi
    have : E i = fun τ => E i τ := rfl
    rw [this]
    simp only [hE]
    refine CorollariesCondition_10.mprInProof _ fun r _ => CorollariesCondition_10.mul hp (I := (subringInProof_6 p).toAddSubgroup)
      (fun x hx y hy => mulMembership_12 hx hy)
      (CorollariesCondition_10.pow hp (toAddSubgroupGtPeriodic _) r) ?_
    rw [hgs i hi]
    exact CorollariesCondition_10.addSubgroupGtOfComplex p l hl hσ (fun n => hc i hi (l * n + r))
      (periodicQParamGtAdd hp hAlgebraMapNeZero (hF i hi) r) (periodicQParamGtAdd hp hAlgebraMapNeZero (hH i hi) r)
  have hfin := (((CoeffCondition_8.mvPolynomialGt_13 l (hW1Impl.intermediateFieldGt hW2Impl)).intermediateFieldGt (CoeffCondition_8.mprInProof s fun i hi =>
    CoeffCondition_8.mul hp hM (CoeffCondition_8.pow hp (toAddSubgroupGtMvPolynomial (some i)) l)
      (mvPolynomialGt_6 (hEx i hi)))))
  convert hfin using 1
  funext τ
  have hprodImpl := mvPolynomialIdentity_106 hp hAlgebraMapNeZero s hF τ
  have hEvalEqZero_4 : (fun r : Fin l => ∑ i ∈ s, MvPolynomial.X i *
      MvPolynomial.C (periodicQParam_2 p A l r (c i) τ)) = G τ := by
    funext r
    rw [hG]
    exact Finset.sum_congr rfl fun i hi => by rw [hgs i hi]
  rw [hEvalEqZero_4, matrixEqPolynomial_2 hQ] at hprodImpl
  have hpowImpl : ∀ r : Fin l, G τ r ^ l =
      ∑ i ∈ s, MvPolynomial.X i ^ l * MvPolynomial.C (g i r τ ^ l) + l * Ψ τ r := by
    intro r
    have := congrArg (MvPolynomial.eval₂Hom (Int.castRingHom (MvPolynomial ι ℂ))
      fun i => MvPolynomial.X i * MvPolynomial.C (g i r τ)) hΦ
    simpa [hG, hΨ, map_sum, mul_pow] using this
  have hk : ((ofComplexInProof l none τ : ℍ) : ℂ) = l * τ := by
    have himImpl : 0 < ((l : ℂ) * τ).im := by
      simpa [Complex.mul_im] using mul_pos (Nat.cast_pos.mpr hAlgebraMapNeZero : (0 : ℝ) < l) τ.im_pos
    simp only [ofComplexInProof]
    rw [ofComplex_apply_of_im_pos himImpl]
  have hPeriodicIdentity_2 : ∀ i ∈ s, H i τ = ∑ r : Fin l, Function.Periodic.qParam p τ ^ (r : ℕ) *
      periodicQParam_2 p A l r (fun n => σ (c i n)) (ofComplexInProof l none τ) := by
    intro i hi
    have h1 := (hH i hi).ofComplexEqExp hp hAlgebraMapNeZero (ofComplexInProof l none τ) 0
    have h2 : ofComplex ((((ofComplexInProof l none τ : ℍ) : ℂ) + p * ((0 : ℕ) : ℂ)) / l) = τ := by
      simp [hk, hAlgebraMapNeZero.ne', ofComplex_apply]
    have h3 : Function.Periodic.qParam ((l : ℝ) * p) (ofComplexInProof l none τ) =
        Function.Periodic.qParam p τ := by
      simp only [Function.Periodic.qParam, hk]
      congr 1
      push_cast
      have hl' : (l : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hAlgebraMapNeZero.ne'
      have hp' : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne'
      rw [div_eq_div_iff (mul_ne_zero hl' hp') hp']
      ring
    rw [h2] at h1
    rw [h1]
    simp [h3]
  have hPeriodicIdentity : ∀ i ∈ s, E i τ = ∑ r : Fin l, Function.Periodic.qParam p τ ^ (r : ℕ) * g i r τ ^ l -
      H i τ := by
    intro i hi
    rw [hE, hPeriodicIdentity_2 i hi, ← Finset.sum_sub_distrib]
    simp only [mul_sub]
  have hsum : MvPolynomial.rename some (∑ r : Fin l,
      MvPolynomial.C (Function.Periodic.qParam p τ) ^ (r : ℕ) * G τ r ^ l) =
      ∑ i ∈ s, MvPolynomial.X (some i) ^ l * MvPolynomial.C (∑ r : Fin l,
        Function.Periodic.qParam p τ ^ (r : ℕ) * g i r τ ^ l) +
      (l : MvPolynomial (Option ι) ℂ) * MvPolynomial.rename some (∑ r : Fin l,
        MvPolynomial.C (Function.Periodic.qParam p τ) ^ (r : ℕ) * Ψ τ r) := by
    simp only [hpowImpl, mul_add, Finset.sum_add_distrib, map_add, Finset.mul_sum, map_sum, map_mul,
      map_pow, map_natCast, MvPolynomial.rename_X, MvPolynomial.rename_C]
    rw [Finset.sum_comm]
    refine congrArg₂ (· + ·) ?_ ?_
    · exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun r _ => by ring
    · exact Finset.sum_congr rfl fun r _ => by ring
  rw [hprodImpl, map_add, map_sub, map_mul, map_pow, map_natCast, MvPolynomial.optionEquivLeft_symm_X,
    mvPolynomialIdentity_205, hsum, mvPolynomialEqSupport_11, MvPolynomial.coe_eval₂Hom]
  have hMvPolynomialIdentity_53 : ∑ i ∈ s, MvPolynomial.X (some i) ^ l * MvPolynomial.C (E i τ) =
      ∑ i ∈ s, MvPolynomial.X (some i) ^ l * MvPolynomial.C (∑ r : Fin l,
        Function.Periodic.qParam p τ ^ (r : ℕ) * g i r τ ^ l) -
      ∑ i ∈ s, MvPolynomial.X (some i) ^ l * MvPolynomial.C (H i τ) := by
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun i hi => by rw [hPeriodicIdentity i hi, map_sub, mul_sub]
  rw [hMvPolynomialIdentity_53]
  ring

end Corollaries
