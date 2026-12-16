import P.AbcPolynomialMethod.AllDegreesAbcConstants.NumberFieldMvPolynomialCondition
import P.AbcPolynomialMethod.AllDegreesAbcConstants.LtOfLtOfLeUnfold

section

open scoped BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm.WeightedHomogenization
open ArithmeticProofFramework ArithmeticProofFramework.PrimePowerModules.WittCoordinatePolynomials MvPolynomial NumberField
open Arithmetic.modularFormCard (varLocalHeight)
open Arithmetic.E.ConstantHAbcStatementCondition (ArithmeticCarrier ArithmeticCarrier_3 aevalIff_5 inrInProof mvPolynomialSupport zilberPinkHeightsIdentity traceEqMul mvPolynomialSupport_2)

namespace SlowSmallTheory

section integersInProof
variable {F : Type} [Field F] [NumberField F]

theorem valueEqZero_485 {x : 𝓞 F} (hx : house (x : F) ≤ 1) : varLocalHeight x = 0 := by
  simp [varLocalHeight, max_eq_left hx]

theorem valueEqZero_458 {x : 𝓞 F} (hx : x = 0 ∨ x = 1 ∨ x = -1) : varLocalHeight x = 0 := by
  apply valueEqZero_485
  rcases hx with rfl | rfl | rfl
  · have h := house_intCast (K := F) 0
    simp at h
    simp [h]
  · have h := house_intCast (K := F) 1
    simp at h
    simp [h]
  · have h := house_intCast (K := F) (-1)
    simp at h
    simp [h]

theorem valueNonneg_84 (x : 𝓞 F) : 0 ≤ varLocalHeight x := Real.log_nonneg (le_max_left _ _)

end integersInProof

section Weights
variable {ι : Type}

theorem powLePowRightLeTransLe (n k : ℕ) (τ : ι → ℝ) (hτ : ∀ l, 0 ≤ τ l ∧ τ l ≤ 1 / 4) (l : ι) : zilberPinkHeightsIdentity n k τ l ≤
    (n + 1) * k ^ 2 := by
  unfold zilberPinkHeightsIdentity mvPolynomialSupport
  apply Nat.ceil_le.mpr
  push_cast
  have h1 := (hτ l).2
  have h2 : (0 : ℝ) ≤ (n + 1) * k ^ 2 := by positivity
  nlinarith

theorem finsuppLeSum_3 (w : ι → ℕ) (K : ℕ) (hw : ∀ l, w l ≤ K) (a : ι →₀ ℕ) :
    Finsupp.weight w a ≤ K * a.sum fun _ e => e := by
  rw [Finsupp.weight_apply, Finsupp.sum, Finsupp.sum, Finset.mul_sum]
  refine Finset.sum_le_sum fun l _ => ?_
  rw [smul_eq_mul, mul_comm K]
  exact Nat.mul_le_mul_left _ (hw l)

end Weights

section MvPolynomialAlgebraicIndependent
variable {ι : Type} {s : ℕ}

def finsuppMapDomain (a : ι →₀ ℕ) (e : ℕ) : ArithmeticCarrier ι Unit s →₀ ℕ :=
  Finsupp.mapDomain Sum.inl a + Finsupp.single (aevalIff_5 : ArithmeticCarrier ι Unit s) e

theorem inlIdentity_30 (a : ι →₀ ℕ) (e : ℕ) (l : ι) : finsuppMapDomain (s := s) a e (Sum.inl l) = a l := by
  simp [finsuppMapDomain, Finsupp.mapDomain_apply_of_injective Sum.inl_injective, aevalIff_5]

theorem sumUnfold (a : ι →₀ ℕ) (e : ℕ) :
    ((finsuppMapDomain (s := s) a e).sum fun _ e => e) = (a.sum fun _ e => e) + e := by
  unfold finsuppMapDomain
  rw [Finsupp.sum_add_index' (fun _ => rfl) (fun _ _ _ => rfl),
    Finsupp.sum_mapDomain_index (fun _ => rfl) (fun _ _ _ => rfl), Finsupp.sum_single_index rfl]

theorem injectiveInProof_50 (w : ι → ℕ) (E : ℕ) {a b : ι →₀ ℕ}
    (h : finsuppMapDomain (s := s) a (E - Finsupp.weight w a) = finsuppMapDomain (s := s) b (E - Finsupp.weight w b)) :
        a = b := by
  ext l
  rw [← inlIdentity_30 (s := s) a (E - Finsupp.weight w a) l, h, inlIdentity_30]

theorem mvPolynomialInProof_472 {R : Type} [CommSemiring R] (w : ι → ℕ) (E : ℕ) (U : MvPolynomial ι R)
    (b : ArithmeticCarrier ι Unit s →₀ ℕ) :
    (mvPolynomialInProof_76 (s := s) w E U).coeff b = 0 ∨ ∃ a, (mvPolynomialInProof_76 (s := s) w E U).coeff b = U.coeff a := by
  classical
  have hsum : (mvPolynomialInProof_76 (s := s) w E U).coeff b =
      ∑ a ∈ U.support, if finsuppMapDomain (s := s) a (E - Finsupp.weight w a) = b then U.coeff a else 0 := by
    unfold mvPolynomialInProof_76
    rw [coeff_sum]
    simp only [coeff_monomial, finsuppMapDomain]
    exact Finset.sum_congr rfl fun a _ => by congr
  rw [hsum]
  by_cases h : ∃ a ∈ U.support, finsuppMapDomain (s := s) a (E - Finsupp.weight w a) = b
  · obtain ⟨a, ha, hab⟩ := h
    right
    refine ⟨a, ?_⟩
    rw [Finset.sum_eq_single_of_mem a ha (fun a' _ hNeInProof => by
      rw [ite_eq_right_iff]
      intro h'
      exact (hNeInProof (injectiveInProof_50 w E (h'.trans hab.symm))).elim),
      ite_eq_left_iff.mpr fun h' => (h' hab).elim]
  · left
    refine Finset.sum_eq_zero fun a ha => by
      rw [ite_eq_right_iff]
      intro h'
      exact (h ⟨a, ha, h'⟩).elim

theorem mvPolynomialInProof_497 {R : Type} [CommSemiring R] (w : ι → ℕ) (E D : ℕ) (U : MvPolynomial ι R)
    (hU : U.totalDegree ≤ D) : (mvPolynomialInProof_76 (s := s) w E U).totalDegree ≤ D + E := by
  unfold mvPolynomialInProof_76
  refine (totalDegree_finsetSum _ _).trans (Finset.sup_le fun a ha => ?_)
  refine (totalDegree_monomial_le _ _).trans ?_
  change ((finsuppMapDomain (s := s) a (E - Finsupp.weight w a)).sum fun _ e => e) ≤ D + E
  rw [sumUnfold]
  exact Nat.add_le_add ((le_totalDegree ha).trans hU) (Nat.sub_le _ _)

end MvPolynomialAlgebraicIndependent

section Small
variable {σ R : Type} [CommRing R]

theorem mvPolynomialLeOne_2 (v : σ) : (X v : MvPolynomial σ R).totalDegree ≤ 1 := by
  refine (totalDegree_monomial_le _ _).trans ?_
  simp [Finsupp.sum_single_index]

theorem mvPolynomialBound_6 (a b : σ) : (X a * X b : MvPolynomial σ R).totalDegree ≤ 2 :=
  (totalDegree_mul _ _).trans (Nat.add_le_add (mvPolynomialLeOne_2 a) (mvPolynomialLeOne_2 b))

theorem mvPolynomialEqMonomial_9 (a b : σ) :
    (X a * X b : MvPolynomial σ R) = monomial (Finsupp.single a 1 + Finsupp.single b 1) 1 := by
  rw [X, X, monomial_mul_monomial, one_mul]

theorem mvPolynomialIdentity_315 (v a b : σ) (hva : v ≠ a) (hvb : v ≠ b) (m : σ →₀ ℕ) :
    (X v - X a * X b : MvPolynomial σ R).coeff m = 0 ∨
        (X v - X a * X b : MvPolynomial σ R).coeff m = 1 ∨
      (X v - X a * X b : MvPolynomial σ R).coeff m = -1 := by
  classical
  have hNeInProof : Finsupp.single v 1 ≠ Finsupp.single a 1 + Finsupp.single b 1 := by
    intro h
    have := congrArg (fun f => f v) h
    simp [Ne.symm hva, Ne.symm hvb] at this
  rw [mvPolynomialEqMonomial_9, MvPolynomial.coeff_sub, coeff_X, coeff_monomial]
  split_ifs with h1 h2 h2
  · exact absurd (h1.trans h2.symm) hNeInProof
  · simp
  · simp
  · simp

theorem mvPolynomialIdentity_231 (c t d a : σ) (hcd : c ≠ d) (hca : c ≠ a) (m : σ →₀ ℕ) :
    (X c * X t + X d * X a - 1 : MvPolynomial σ R).coeff m = 0 ∨
      (X c * X t + X d * X a - 1 : MvPolynomial σ R).coeff m = 1 ∨
      (X c * X t + X d * X a - 1 : MvPolynomial σ R).coeff m = -1 := by
  classical
  have h12 : Finsupp.single c 1 + Finsupp.single t 1 ≠ Finsupp.single d 1 + Finsupp.single a 1 := by
    intro h
    have := congrArg (fun f => f c) h
    simp [Finsupp.single_apply, Ne.symm hcd, Ne.symm hca] at this
  have h1 : Finsupp.single c 1 + Finsupp.single t 1 ≠ 0 := by
    intro h
    have := congrArg (fun f => f c) h
    simp at this
  have h2 : Finsupp.single d 1 + Finsupp.single a 1 ≠ 0 := by
    intro h
    have := congrArg (fun f => f d) h
    simp at this
  rw [mvPolynomialEqMonomial_9, mvPolynomialEqMonomial_9, MvPolynomial.coeff_sub, MvPolynomial.coeff_add, coeff_monomial,
      coeff_monomial,
    MvPolynomial.coeff_one]
  split_ifs with e1 e2 e3Impl e3Impl e2 e3Impl e3Impl
  · exact absurd (e1.trans e2.symm) h12
  · exact absurd (e1.trans e2.symm) h12
  · exact absurd (e1.trans e3Impl.symm) h1
  · simp
  · exact absurd (e2.trans e3Impl.symm) h2
  · simp
  · simp
  · simp

end Small

section Slow
variable {F : Type} [Field F] [NumberField F] {σ : Type}

theorem mulZeroInProof (K Q : ℕ) (J : ℝ) (P : MvPolynomial σ (𝓞 F)) (hK : 2 ≤ K) (hJImpl : 0 ≤ J)
    (hP : P.totalDegree ≤ 2) (hc : ∀ m, P.coeff m = 0 ∨ P.coeff m = 1 ∨ P.coeff m = -1) :
        TotalDegreeCoeffCondition K Q J P := by
  refine ⟨hP.trans hK, fun m => ?_⟩
  rw [valueEqZero_458 (hc m), mul_zero]
  exact hJImpl

end Slow

theorem powBoundInProof_170 (n k : ℕ) (hk : 1 ≤ k) (hnk : n ≤ k) : k + (n + 1) * k ^ 2 * k ≤ traceEqMul k := by
  unfold traceEqMul
  have h1 : k ≤ k ^ 8 := Nat.le_self_pow (by norm_num) k
  have h2 : (n + 1) * k ^ 2 * k ≤ 2 * k ^ 8 :=
    calc (n + 1) * k ^ 2 * k ≤ (2 * k) * k ^ 2 * k := by gcongr; omega
      _ = 2 * k ^ 4 := by ring
      _ ≤ 2 * k ^ 8 := by gcongr; omega
  omega

end SlowSmallTheory

open SlowSmallTheory in
theorem leTransUnfold : NumberFieldMvPolynomialCondition_73 := by
  intro F _ _ ι κ n s k hn hnk AevalIdentitySubmoduleSystem Q' J ρ u τ hJImpl hQ hτ hρ i
  have hk : 1 ≤ k := le_trans hn hnk
  have hscImpl : (1 : ℝ) ≤ (mvPolynomialSupport_2 k : ℝ) := by
    unfold mvPolynomialSupport_2
    exact_mod_cast (by omega : 1 ≤ 4 * k)
  have hJ' : 0 ≤ (mvPolynomialSupport_2 k : ℝ) * J := mul_nonneg (Nat.cast_nonneg _) hJImpl.le
  have hK : 2 ≤ traceEqMul k := by
    unfold traceEqMul
    have : 1 ≤ k ^ 8 := Nat.one_le_pow _ _ hk
    omega
  rcases i with i | ⟨⟨j, f⟩, a⟩
  · show TotalDegreeCoeffCondition (traceEqMul k) Q' (mvPolynomialSupport_2 k * J) (mvPolynomialInProof_76 (s := s) (zilberPinkHeightsIdentity n k τ) (supportSup_2 n k τ ρ i) (ρ i))
    have hE : supportSup_2 n k τ ρ i ≤ (n + 1) * k ^ 2 * k := by
      unfold supportSup_2
      refine Finset.sup_le fun b hb => ?_
      exact (finsuppLeSum_3 _ _ (powLePowRightLeTransLe n k τ hτ) b).trans
        (Nat.mul_le_mul_left _ ((le_totalDegree hb).trans (hρ i).1))
    refine ⟨(mvPolynomialInProof_497 _ _ k _ (hρ i).1).trans ?_, fun b => ?_⟩
    · exact (Nat.add_le_add_left hE k).trans (powBoundInProof_170 n k hk hnk)
    · rcases mvPolynomialInProof_472 (s := s) (zilberPinkHeightsIdentity n k τ) (supportSup_2 n k τ ρ i) (ρ i) b with h | ⟨c, h⟩
      · rw [h, valueEqZero_458 (Or.inl rfl), mul_zero]
        exact hJ'
      · rw [h]
        have hQc : (Q' : ℝ) ≤ AevalIdentitySubmoduleSystem := by exact_mod_cast (by omega : Q' ≤ AevalIdentitySubmoduleSystem)
        calc (Q' : ℝ) * varLocalHeight ((ρ i).coeff c) ≤ AevalIdentitySubmoduleSystem * varLocalHeight ((ρ i).coeff c) :=
              mul_le_mul_of_nonneg_right hQc (valueNonneg_84 _)
          _ ≤ J := (hρ i).2 c
          _ ≤ mvPolynomialSupport_2 k * J := le_mul_of_one_le_left hJImpl.le hscImpl
  · fin_cases a
    · show TotalDegreeCoeffCondition (traceEqMul k) Q' (mvPolynomialSupport_2 k * J) (X (Sum.inl (u j)) - X (inrInProof j f 0) * X (inrInProof j f 1))
      refine mulZeroInProof _ _ _ _ hK hJ' ?_
          (mvPolynomialIdentity_315 _ _ _ (by simp [inrInProof]) (by simp [inrInProof]))
      exact (totalDegree_sub _ _).trans (max_le ((mvPolynomialLeOne_2 _).trans (by norm_num))
        (mvPolynomialBound_6 _ _))
    · show TotalDegreeCoeffCondition (traceEqMul k) Q' (mvPolynomialSupport_2 k * J) (X (inrInProof j f 2) * X aevalIff_5 + X (inrInProof j f 3) * X (inrInProof j f 0) - 1)
      refine mulZeroInProof _ _ _ _ hK hJ' ?_
        (mvPolynomialIdentity_231 _ _ _ _ (by simp [inrInProof]) (by simp [inrInProof]))
      refine (totalDegree_sub _ _).trans (max_le ((totalDegree_add _ _).trans
        (max_le (mvPolynomialBound_6 _ _) (mvPolynomialBound_6 _ _))) ?_)
      rw [totalDegree_one]
      norm_num

end Arithmetic.AllDegreesForm.WeightedHomogenization

end

end

section

open scoped BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm.WeightedHomogenization
open ArithmeticProofFramework ArithmeticProofFramework.PrimePowerModules.WittCoordinatePolynomials MvPolynomial NumberField
open Arithmetic.E.ConstantHAbcStatementCondition (ArithmeticCarrier ArithmeticCarrier_3 aevalIff_5 inrInProof mvPolynomialSupport mvPolynomialSupport_3 zilberPinkHeightsIdentity traceEqMul mvPolynomialSupport_2 subgroupInProof_14 inlSubgroup inrAevalIff_2 inrAevalIff logMvPolynomial)

namespace RenameMonomialCoeAevalEqEvalTheory

section Hom
variable {ι : Type} {s : ℕ}

theorem aevalIdentity_135 {R A : Type} [CommSemiring R] [CommSemiring A] [Algebra R A]
    (x : ι → A) (T : A)
    (w : ι → ℕ) (a : ι →₀ ℕ) (c : R) :
    aeval (fun i => x i * T ^ w i) (monomial a c) =
        aeval x (monomial a c) * T ^ Finsupp.weight w a := by
  rw [aeval_monomial, aeval_monomial, Finsupp.prod, Finsupp.prod, Finsupp.weight_apply, Finsupp.sum]
  simp only [mul_pow, Finset.prod_mul_distrib, ← pow_mul, smul_eq_mul]
  rw [Finset.prod_pow_eq_pow_sum]
  have hs : ∑ i ∈ a.support, w i * a i = ∑ i ∈ a.support, a i * w i :=
    Finset.sum_congr rfl fun i _ => mul_comm _ _
  rw [hs]
  ring

theorem mvPolynomialInProof_478 {R : Type} [CommSemiring R] (w : ι → ℕ) (E : ℕ) (U : MvPolynomial ι R) :
    mvPolynomialInProof_76 (s := s) w E U = ∑ a ∈ U.support,
      rename Sum.inl (monomial a (U.coeff a)) * X
          (aevalIff_5 : ArithmeticCarrier ι Unit s) ^ (E - Finsupp.weight w a) := by
  unfold mvPolynomialInProof_76
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [rename_monomial, X_pow_eq_monomial, monomial_mul_monomial, mul_one]

theorem aevalMvPolynomial_8 {R A : Type} [CommSemiring R] [CommSemiring A] [Algebra R A] (w : ι → ℕ) (E : ℕ)
    (U : MvPolynomial ι R) (x : ArithmeticCarrier ι Unit s → A) (y : ι → A)
    (hx : ∀ i, x (Sum.inl i) = y i * x aevalIff_5 ^ w i)
    (hE : ∀ a ∈ U.support, Finsupp.weight w a ≤ E) :
    aeval x (mvPolynomialInProof_76 (s := s) w E U) = x aevalIff_5 ^ E * aeval y U := by
  have hxl : x ∘ Sum.inl = fun i => y i * x aevalIff_5 ^ w i := funext hx
  conv_rhs => rw [U.as_sum]
  rw [mvPolynomialInProof_478, map_sum, map_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun a ha => ?_
  rw [map_mul, map_pow, aeval_X, aeval_rename, hxl, aevalIdentity_135, mul_assoc, ← pow_add,
    Nat.add_sub_cancel' (hE a ha), mul_comm]

end Hom

section Field
variable {F : Type} [Field F] [NumberField F] {ι κ : Type} {s : ℕ}

omit [NumberField F] in
theorem aevalIdentity_159 (z : ι → 𝓞 F) (U : MvPolynomial ι (𝓞 F)) :
    aeval (fun i => (z i : F)) U = ((eval z U : 𝓞 F) : F) := by
  have h := aeval_algebraMap_apply F z U
  rw [← coe_aeval_eq_eval]
  exact h

def valuationIdentity_4 (n k q : ℕ) (J : ℝ) (τ : ι → ℝ) (z : ι → 𝓞 F) (u : ℕ → ι) (c : ℕ → 𝓞 F) :
    ArithmeticCarrier ι Unit s → F :=
  fun l => (inlInr_19 n k q J z u c l : F) / (q : F) ^ inlInr_20 n k q J τ z u l

theorem valuationIdentity_70 (n k q : ℕ) (J : ℝ) (τ : ι → ℝ) (z : ι → 𝓞 F) (u : ℕ → ι) (c : ℕ → 𝓞 F) :
    valuationIdentity_4 (s := s) n k q J τ z u c aevalIff_5 = 1 / (q : F) ^ logMvPolynomial n k q J := by
  simp [valuationIdentity_4, inlInr_19, inlInr_20, aevalIff_5]

theorem valuationIdentity_96 (n k q : ℕ) (J : ℝ) (τ : ι → ℝ) (z : ι → 𝓞 F) (u : ℕ → ι) (c : ℕ → 𝓞 F) (l : ι) :
    valuationIdentity_4 (s := s) n k q J τ z u c (Sum.inl l) =
      (z l : F) * valuationIdentity_4 (s := s) n k q J τ z u c aevalIff_5 ^ zilberPinkHeightsIdentity n k τ l := by
  rw [valuationIdentity_70, div_pow, one_pow, mul_one_div, ← pow_mul]
  rfl

theorem aevalValuationIdentity {n k q : ℕ} {J : ℝ} {τ : ι → ℝ} {z : ι → 𝓞 F} {u : ℕ → ι} {c : ℕ → 𝓞 F}
    {ρ : κ → MvPolynomial ι (𝓞 F)} (hρ : ∀ i, eval z (ρ i) = 0) (i : κ) :
    aeval (valuationIdentity_4 (s := s) n k q J τ z u c)
        (mvPolynomialInProof_76 (s := s) (zilberPinkHeightsIdentity n k τ) (supportSup_2 n k τ ρ i) (ρ i)) = 0 := by
  have hE : ∀ a ∈ (ρ i).support, Finsupp.weight (zilberPinkHeightsIdentity n k τ) a ≤ supportSup_2 n k τ ρ i := fun a ha =>
    Finset.le_sup (f := fun a => Finsupp.weight (zilberPinkHeightsIdentity n k τ) a) ha
  rw [aevalMvPolynomial_8 (zilberPinkHeightsIdentity n k τ) (supportSup_2 n k τ ρ i) (ρ i) _ (fun l => (z l : F))
      (valuationIdentity_96 n k q J τ z u c) hE,
    aevalIdentity_159, hρ i]
  simp

theorem aevalValuationIdentity_2 {n k q : ℕ} {J : ℝ} {τ : ι → ℝ} {z : ι → 𝓞 F} {u : ℕ → ι} {c : ℕ → 𝓞 F}
    (hq : (q : F) ≠ 0) (j : Fin s) :
    aeval (valuationIdentity_4 (s := s) n k q J τ z u c)
      (X (Sum.inl (u j)) - X (inrInProof j () 0) * X (inrInProof j () 1) :
          MvPolynomial (ArithmeticCarrier ι Unit s) (𝓞 F)) = 0 := by
  rw [map_sub, map_mul, aeval_X, aeval_X, aeval_X]
  simp [valuationIdentity_4, inlInr_19, inlInr_20, inrInProof]
  field_simp
  ring

theorem aevalValuationIdentity_3 {n k q : ℕ} {J : ℝ} {τ : ι → ℝ} {z : ι → 𝓞 F} {u : ℕ → ι} {c : ℕ → 𝓞 F}
    (hq : (q : F) ≠ 0) (j : Fin s) :
    aeval (valuationIdentity_4 (s := s) n k q J τ z u c)
      (X (inrInProof j () 2) * X aevalIff_5 + X (inrInProof j () 3) * X (inrInProof j () 0) - 1 :
          MvPolynomial (ArithmeticCarrier ι Unit s) (𝓞 F)) = 0 := by
  rw [map_sub, map_add, map_mul, map_mul, aeval_X, aeval_X, aeval_X, aeval_X, map_one, valuationIdentity_70]
  simp [valuationIdentity_4, inlInr_19, inlInr_20, inrInProof]
  field_simp
  ring

end Field

end RenameMonomialCoeAevalEqEvalTheory

open RenameMonomialCoeAevalEqEvalTheory in
theorem castNeZeroNeZero_3 : NumberFieldMvPolynomialCondition_50 := by
  intro F _ _ ι κ n s k J z ρ u τ q c hq hρ
  have hq0Impl : (q : F) ≠ 0 := Nat.cast_ne_zero.mpr hq.ne_zero
  refine ⟨fun i => ?_, fun j hj => ?_⟩
  · change aeval (valuationIdentity_4 n k q J τ z u c) (relativeLogHeightImpl n k τ (supportSup_2 n k τ ρ) ρ u i) = 0
    rcases i with i | ⟨⟨j, f⟩, a⟩
    · exact aevalValuationIdentity hρ i
    · cases f
      fin_cases a
      · exact aevalValuationIdentity_2 hq0Impl j
      · exact aevalValuationIdentity_3 hq0Impl j
  · simp only [arithmeticAllDegreesForm_6, inrAevalIff, hj, ↓reduceDIte]
    rfl

end Arithmetic.AllDegreesForm.WeightedHomogenization

end

end

section

open scoped BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm.WeightedHomogenization
open ArithmeticProofFramework ArithmeticProofFramework.PrimePowerModules.WittCoordinatePolynomials MvPolynomial NumberField
open Arithmetic.E.ConstantHAbcStatementCondition (mvPolynomialSupport zilberPinkHeightsIdentity)

namespace SupportMapSubsetCeilLeTheory

theorem powLePowRightLeTransLe {ι : Type} (n k : ℕ) (τ : ι → ℝ) (hτ : ∀ l, 0 ≤ τ l ∧ τ l ≤ 1 / 4) (l : ι) :
    zilberPinkHeightsIdentity n k τ l ≤ (n + 1) * k ^ 2 := by
  unfold zilberPinkHeightsIdentity mvPolynomialSupport
  rw [Nat.ceil_le]
  have h := (hτ l).2
  push_cast
  nlinarith [(hτ l).1, show (0 : ℝ) ≤ ((n : ℝ) + 1) * (k : ℝ) ^ 2 by positivity]

theorem finsuppLeSum_2 {ι : Type} (w : ι → ℕ) (C : ℕ) (hw : ∀ l, w l ≤ C) (a : ι →₀ ℕ) :
    Finsupp.weight w a ≤ C * a.sum fun _ e => e := by
  rw [Finsupp.weight_apply, Finsupp.sum, Finsupp.sum, Finset.mul_sum]
  refine Finset.sum_le_sum fun l _ => ?_
  rw [smul_eq_mul, mul_comm C]
  exact Nat.mul_le_mul_left _ (hw l)

end SupportMapSubsetCeilLeTheory

open SupportMapSubsetCeilLeTheory in
theorem supportMapSubsetSupLe : NumberFieldMvPolynomialCondition_70 := by
  intro F _ _ ι κ n k τ ρ R _ σ hτ hdegImpl i
  have hsub := support_map_subset σ (ρ i)
  refine ⟨?_, fun a ha => ?_, ?_⟩
  · exact Finset.sup_le fun a ha => (le_totalDegree (hsub ha)).trans (hdegImpl i)
  · exact Finset.le_sup (f := fun a => Finsupp.weight (zilberPinkHeightsIdentity n k τ) a) (hsub ha)
  · refine Finset.sup_le fun a ha => ?_
    calc Finsupp.weight (zilberPinkHeightsIdentity n k τ) a ≤ (n + 1) * k ^ 2 * a.sum fun _ e => e :=
          finsuppLeSum_2 _ _ (powLePowRightLeTransLe n k τ hτ) a
      _ ≤ (n + 1) * k ^ 2 * k := Nat.mul_le_mul_left _ ((le_totalDegree ha).trans (hdegImpl i))
      _ = (n + 1) * k ^ 3 := by ring

end Arithmetic.AllDegreesForm.WeightedHomogenization

end

end

namespace Arithmetic.AllDegreesForm.WeightedHomogenization

theorem logNonneg_4 : CardMvPolynomialCondition_3 := logNonneg_27 finrankFinrankPos subgroupNonnegValuePos ltOfLtOfLeOneDivPos

theorem arithmeticAllDegreesForm : NumberFieldCardCondition_6 := arithmeticAllDegreesForm_28 leTransUnfold castNeZeroNeZero_3

theorem tagInProof_3 : NumberFieldMvPolynomialCondition_33 := supportSupFinCases tagInProof supportMapSubsetSupLe

end Arithmetic.AllDegreesForm.WeightedHomogenization
