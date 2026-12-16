module
public import P.DiophantineApplications.CrossRatioHeights.LiftConditionCondition
public import P.DiophantineApplications.CrossRatioHeights.EncardCondition2

@[expose] public section

noncomputable section

namespace Arithmetic.PreperiodicPoints

open MvPolynomial

namespace LiftConditionCondition_24

variable {F : Type} [Field F] {δ : ℕ}

def finsuppSingle_50 (δ : ℕ) (i : Fin (δ + 1)) : Fin 2 →₀ ℕ := Finsupp.single 0 (i : ℕ) + Finsupp.single 1 (δ - i)

theorem finsuppSingleEqI (i : Fin (δ + 1)) : finsuppSingle_50 δ i 0 = i := by simp [finsuppSingle_50]

theorem finsuppSingleEqSub_2 (i : Fin (δ + 1)) : finsuppSingle_50 δ i 1 = δ - i := by simp [finsuppSingle_50]

theorem injectiveFinsuppSingle_5 : Function.Injective (finsuppSingle_50 δ) := by
  intro i j h
  have h0 := congrArg (fun m => m 0) h
  simp only [finsuppSingleEqI] at h0
  exact Fin.ext h0

theorem finsuppSingleEqM {p : MvPolynomial (Fin 2) F} (hp : p.IsHomogeneous δ)
    {m : Fin 2 →₀ ℕ} (hm : p.coeff m ≠ 0) : ∃ i, finsuppSingle_50 δ i = m := by
  have h := hp hm
  have h2 : m 0 + m 1 = δ := by
    simpa [Finsupp.weight_apply, Finsupp.sum_fintype, Fin.sum_univ_two] using h
  refine ⟨⟨m 0, by omega⟩, ?_⟩
  ext j
  fin_cases j <;> simp [finsuppSingle_50]; omega

def mvPolynomialInProof_739 (c : Fin (δ + 1) → F) : MvPolynomial (Fin 2) F := ∑ i, monomial (finsuppSingle_50 δ i) (c i)

theorem mvPolynomialIdentity_485 (c : Fin (δ + 1) → F) (i : Fin (δ + 1)) : (mvPolynomialInProof_739 c).coeff (finsuppSingle_50 δ i) = c i := by
  simp [mvPolynomialInProof_739, coeff_monomial, injectiveFinsuppSingle_5.eq_iff]

theorem mvPolynomialIsHomogeneous_74 (c : Fin (δ + 1) → F) : (mvPolynomialInProof_739 c).IsHomogeneous δ := by
  refine IsHomogeneous.sum _ _ _ fun i _ => isHomogeneous_monomial _ ?_
  simp only [finsuppSingle_50, map_add, Finsupp.degree_single]
  omega

theorem evalEqSum_16 (c : Fin (δ + 1) → F) (t : F) : eval ![t, 1] (mvPolynomialInProof_739 c) = ∑ i, c i * t ^ (i : ℕ) := by
  simp only [mvPolynomialInProof_739, map_sum, eval_monomial]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finsupp.prod_fintype _ _ (fun _ => pow_zero _), Fin.prod_univ_two, finsuppSingleEqI,
    finsuppSingleEqSub_2]
  simp

theorem pEqMvPolynomial {p : MvPolynomial (Fin 2) F} (hp : p.IsHomogeneous δ) :
    p = mvPolynomialInProof_739 fun i => p.coeff (finsuppSingle_50 δ i) := by
  ext m
  by_cases h : ∃ i, finsuppSingle_50 δ i = m
  · obtain ⟨i, rfl⟩ := h
    rw [mvPolynomialIdentity_485]
  · have h1 : p.coeff m = 0 := by
      by_contra hNeInProof
      exact h (finsuppSingleEqM hp hNeInProof)
    have h2 : (mvPolynomialInProof_739 fun i => p.coeff (finsuppSingle_50 δ i)).coeff m = 0 := by
      by_contra hNeInProof
      exact h (finsuppSingleEqM (mvPolynomialIsHomogeneous_74 _) hNeInProof)
    rw [h1, h2]

theorem valueEqZero_1301 {a y w : Fin 2 → F} (hw : w ≠ 0) (ha : mLeLog a w = 0)
    (hy : mLeLog y w = 0) : mLeLog a y = 0 := by
  have key : ∀ j, mLeLog a y * w j = 0 := by
    intro j
    simp only [mLeLog] at ha hy ⊢
    fin_cases j
    · simp only [Fin.zero_eta]
      linear_combination y 0 * ha - a 0 * hy
    · simp only [Fin.mk_one]
      linear_combination y 1 * ha - a 1 * hy
  by_contra h
  exact hw (funext fun j => by simpa [h] using key j)

theorem liftCondition_206 (f : MvPolynomialIsHomogeneousAlgebraic_2 F δ) {a : F} {y : Fin 2 → F} (ha : a ≠ 0)
    (hy : f.LiftCondition_2 y) : f.LiftCondition_2 (a • y) := by
  have hlift : ∀ (b : F) (x : Fin 2 → F), f.lift (b • x) = b ^ δ • f.lift x := by
    intro b x
    funext e
    simp only [MvPolynomialIsHomogeneousAlgebraic_2.lift, Pi.smul_apply, smul_eq_mul]
    have hp := f.homogeneous e
    rw [eval_eq, eval_eq, Finset.mul_sum]
    refine Finset.sum_congr rfl fun d hd => ?_
    have hdegImpl : ∑ i ∈ d.support, d i = δ := by
      simpa [Finsupp.weight_apply, Finsupp.sum] using hp (mem_support_iff.mp hd)
    simp only [Pi.smul_apply, smul_eq_mul, mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, hdegImpl]
    ring
  have hiterImpl : ∀ n : ℕ, f.lift^[n] (a • y) = a ^ (δ ^ n) • f.lift^[n] y := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih, hlift, ← pow_mul, pow_succ]
  obtain ⟨hy0, i, j, hij, hb⟩ := hy
  refine ⟨smul_ne_zero ha hy0, i, j, hij, ?_⟩
  rw [hiterImpl, hiterImpl]
  simp only [mLeLog, Pi.smul_apply, smul_eq_mul] at hb ⊢
  linear_combination a ^ δ ^ i * a ^ δ ^ j * hb

theorem existsFinCasesDivEqInvMul (E : Subfield F) (f : MvPolynomialIsHomogeneousAlgebraic_2 F δ) (hE : ∀ t : F, f.LiftCondition_2 ![t, 1] → t ∈ E)
    {y : Fin 2 → F} (hy : f.LiftCondition_2 y) :
    ∃ w : Fin 2 → E, (fun j => (w j : F)) ≠ 0 ∧ mLeLog y (fun j => (w j : F)) = 0 := by
  by_cases h1 : y 1 = 0
  · refine ⟨![1, 0], fun h => ?_, ?_⟩
    · simpa using congrFun h 0
    · simp [mLeLog, h1]
  · have hs : y 0 / y 1 ∈ E := by
      refine hE _ ?_
      have heq : (![y 0 / y 1, 1] : Fin 2 → F) = (y 1)⁻¹ • y := by
        funext j
        fin_cases j
        · simp [div_eq_inv_mul]
        · simp [h1]
      rw [heq]
      exact liftCondition_206 f (inv_ne_zero h1) hy
    refine ⟨![⟨_, hs⟩, 1], fun h => ?_, ?_⟩
    · simpa using congrFun h 1
    · simp only [mLeLog]
      simp
      field_simp
      ring

def piFinsetIcc {R : Type} [CommRing R] (s : R) (w : Fin 2 → R) (p : Fin 2 × Fin (δ + 1)) : R :=
  s ^ (p.2 : ℕ) * (if p.1 = 0 then w 1 else -w 0)

theorem mapSumMapPowEq {R S : Type} [CommRing R] [CommRing S] (φ : R →+* S) (s : R) (w : Fin 2 → R)
    (p : Fin 2 × Fin (δ + 1)) : φ (piFinsetIcc s w p) = piFinsetIcc (φ s) (fun j => φ (w j)) p := by
  simp [piFinsetIcc, apply_ite φ]

theorem sumEqEval_3 (s : F) (w : Fin 2 → F) (u : Fin 2 × Fin (δ + 1) → F) :
    ∑ p, piFinsetIcc s w p * u p = mLeLog (fun e => eval ![s, 1] (mvPolynomialInProof_739 fun i => u (e, i))) w := by
  rw [Fintype.sum_prod_type, Fin.sum_univ_two]
  simp only [mLeLog, evalEqSum_16, piFinsetIcc, Finset.sum_mul]
  rw [sub_eq_add_neg, ← Finset.sum_neg_distrib]
  congr 1 <;> refine Finset.sum_congr rfl fun i _ => ?_ <;> simp <;> ring

theorem injectiveMemS {α : Type} {s : Set α} {n : ℕ} (h : (n : ℕ∞) ≤ s.encard) :
    ∃ t : Fin n → α, Function.Injective t ∧ ∀ k, t k ∈ s := by
  obtain ⟨T, hTs, isPreconnectedInProof_12⟩ := Set.exists_subset_encard_eq h
  have hfin : T.Finite := Set.finite_of_encard_eq_coe isPreconnectedInProof_12
  have hcard : hfin.toFinset.card = n := by
    have := hfin.encard_eq_coe_toFinset_card
    rw [isPreconnectedInProof_12] at this
    exact_mod_cast this.symm
  let e := Finset.equivFinOfCardEq hcard
  exact ⟨fun k => (e.symm k : α), Subtype.val_injective.comp e.symm.injective,
    fun k => hTs (hfin.mem_toFinset.mp (e.symm k).2)⟩

end LiftConditionCondition_24

open LiftConditionCondition_24 in
theorem hcountLiftCondition : LiftConditionCondition_24 := by
  intro hcountInProof_2 liftInProof_39 hcountInProof_8 scaleInProof_5 hMulEqLeTrans_2 F _ E δ f hE hcountImpl
  have hS : ((2 * δ + 1 : ℕ) : ℕ∞) ≤ {t : F | f.LiftCondition_2 ![t, 1]}.encard := by
    by_contra h
    exact hcountImpl (encardCondition F δ f _ (2 * δ + 1) subset_rfl (not_le.mp h).le)
  obtain ⟨t, ht, htpre⟩ := injectiveMemS hS
  have hEMembership_3 : ∀ k, t k ∈ E := fun k => hE _ (htpre k)
  let x : Fin (2 * δ + 1) → Fin 2 → F := fun k => ![t k, 1]
  have hdist : FormCondition x := by
    intro i j hij
    simp only [x, mLeLog]
    simpa [sub_eq_zero] using ht.ne hij
  choose w hw0 hwy using fun k => existsFinCasesDivEqInvMul E f hE (liftInProof_39 F δ f _ (htpre k))
  let idx : Fin 2 × Fin (δ + 1) ≃ Fin (2 * (δ + 1)) := finProdFinEquiv
  let A : Matrix (Fin (2 * δ + 1)) (Fin (2 * (δ + 1))) E := fun k j =>
    piFinsetIcc (⟨t k, hEMembership_3 k⟩ : E) (w k) (idx.symm j)
  let v : Fin (2 * (δ + 1)) → F := fun j => (f.form (idx.symm j).1).coeff (finsuppSingle_50 δ (idx.symm j).2)
  have hmul : ∀ (u : Fin (2 * (δ + 1)) → F) (k : Fin (2 * δ + 1)),
      (A.map (E.subtype : E →+* F)).mulVec u k =
        mLeLog (fun e => eval (x k) (mvPolynomialInProof_739 fun i => u (idx (e, i)))) (fun j => (w k j : F)) := by
    intro u k
    rw [show x k = ![t k, 1] from rfl, ← sumEqEval_3 (t k) _ (fun p => u (idx p))]
    simp only [Matrix.mulVec, dotProduct]
    rw [← idx.sum_comp]
    refine Finset.sum_congr rfl fun p _ => ?_
    show E.subtype (piFinsetIcc (⟨t k, hEMembership_3 k⟩ : E) (w k) (idx.symm (idx p))) * u (idx p) = _
    rw [mapSumMapPowEq, Equiv.symm_apply_apply]
    rfl
  have hMvPolynomialEqForm : ∀ e, (mvPolynomialInProof_739 fun i => v (idx (e, i))) = f.form e := by
    intro e
    simpa [v] using (pEqMvPolynomial (f.homogeneous e)).symm
  have hv0Impl : v ≠ 0 := by
    intro hvImpl
    have hz : ∀ e, f.form e = 0 := by
      intro e
      rw [← hMvPolynomialEqForm e]
      simp [hvImpl, mvPolynomialInProof_739]
    exact hcountInProof_2 F δ f ![1, 0] (by simp) (funext fun e => by simp [MvPolynomialIsHomogeneousAlgebraic_2.lift, hz e])
  have hAv : (A.map (E.subtype : E →+* F)).mulVec v = 0 := by
    funext k
    rw [hmul]
    simp only [hMvPolynomialEqForm]
    exact hwy k
  have aevalElim_16 : ∀ u, (A.map (E.subtype : E →+* F)).mulVec u = 0 → ∃ a : F, u = a • v := by
    intro u hu
    let P : Fin 2 → MvPolynomial (Fin 2) F := fun e => mvPolynomialInProof_739 fun i => u (idx (e, i))
    have hAlgebraicNumbersDivisibility : ∀ k, mLeLog (fun e => eval (x k) (P e)) (f.lift (x k)) = 0 := by
      intro k
      refine valueEqZero_1301 (hw0 k) ?_ (hwy k)
      rw [← hmul, hu]
      rfl
    have hD : (P 0 * f.form 1 - P 1 * f.form 0).IsHomogeneous (2 * δ) := by
      rw [two_mul]
      exact ((mvPolynomialIsHomogeneous_74 _).mul (f.homogeneous 1)).sub
        ((mvPolynomialIsHomogeneous_74 _).mul (f.homogeneous 0))
    have hD0 := hcountInProof_8 F (2 * δ) _ hD x hdist fun k => by
      simpa [mLeLog, MvPolynomialIsHomogeneousAlgebraic_2.lift] using hAlgebraicNumbersDivisibility k
    obtain ⟨a, ha0, ha1Impl⟩ := scaleInProof_5 F δ f (P 0) (P 1) (mvPolynomialIsHomogeneous_74 _) (mvPolynomialIsHomogeneous_74 _)
      (sub_eq_zero.mp hD0)
    have hPe : ∀ e, P e = C a * f.form e := by
      intro e
      fin_cases e
      · exact ha0
      · exact ha1Impl
    refine ⟨a, funext fun j => ?_⟩
    obtain ⟨⟨e, i⟩, rfl⟩ := idx.surjective j
    calc u (idx (e, i)) = (P e).coeff (finsuppSingle_50 δ i) := (mvPolynomialIdentity_485 (fun i => u (idx (e, i))) i).symm
      _ = (a • v) (idx (e, i)) := by simp [hPe e, coeff_C_mul, v]
  obtain ⟨c, hc0, hc⟩ := hMulEqLeTrans_2 F E (2 * δ + 1) (2 * (δ + 1)) A v hv0Impl hAv aevalElim_16
  refine ⟨c, hc0, fun e m => ?_⟩
  by_cases hm : (f.form e).coeff m = 0
  · rw [hm, mul_zero]
    exact E.zero_mem
  · obtain ⟨i, rfl⟩ := finsuppSingleEqM (f.homogeneous e) hm
    simpa [v] using hc (idx (e, i))

end Arithmetic.PreperiodicPoints
