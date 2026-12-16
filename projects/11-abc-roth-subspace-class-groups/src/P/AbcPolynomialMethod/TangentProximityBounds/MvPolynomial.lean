import P.AbcPolynomialMethod.TangentProximityBounds.Subst
import P.AbcPolynomialMethod.EffectiveAlgebraBounds.SupportCoeff
import P.AbcPolynomialMethod.TangentProximityBounds.MvPolynomial2
import P.AbcPolynomialMethod.ExplicitFieldCounting.ComputableIterate

section

noncomputable section
namespace ExplicitBounds.JacobianCriterionHeights.TopologicalSpaceENNRealCondition
open Arithmetic Arithmetic.V _root_.AbcStatement MvPolynomial Arithmetic.V.EffectiveForm JacobianCriterionHeights.BallEtaleSizedIteratesData
open Fintype (card)

namespace LiftCondition_6

def mvPolynomialInProof_202 {π ι : Type} (Q : MvPolynomial (π ⊕ ι) ℤ) : MvPolynomial ι (MvPolynomial π ℤ) :=
  sumAlgEquiv ℤ ι π (rename Sum.swap Q)

theorem aevalIdentity_76 {π ι F : Type} [CommRing F] (p : π → F) (Q : MvPolynomial (π ⊕ ι) ℤ) :
    subst p Q = map (aeval p).toRingHom (mvPolynomialInProof_202 Q) := by
  unfold subst mvPolynomialInProof_202
  induction Q using MvPolynomial.induction_on with
  | C a => simp
  | add P Q hP hQ => simp only [map_add, hP, hQ]
  | mul_X P k hP =>
    simp only [map_mul, hP]
    congr 1
    rcases k with k | i <;> simp

theorem coeffEqAeval_2 {π ι F : Type} [CommRing F] (p : π → F) (Q : MvPolynomial (π ⊕ ι) ℤ)
    (m : ι →₀ ℕ) :
    (subst p Q).coeff m = aeval p ((mvPolynomialInProof_202 Q).coeff m) := by
  rw [aevalIdentity_76, coeff_map]
  rfl

theorem sumAlgEquivEqCoeff {R S₁ S₂ : Type} [CommSemiring R] (V : MvPolynomial (S₁ ⊕ S₂) R)
    (β : S₁ →₀ ℕ) (γ : S₂ →₀ ℕ) :
    ((sumAlgEquiv R S₁ S₂ V).coeff β).coeff γ = V.coeff (Finsupp.sumElim β γ) := by
  simp [sumAlgEquiv, AddMonoidAlgebra.curryAlgEquiv, AddMonoidAlgebra.curryRingEquiv,
    AddMonoidAlgebra.curryAddEquiv]

theorem finsuppEqDegree_2 {S₁ S₂ : Type} (β : S₁ →₀ ℕ) (γ : S₂ →₀ ℕ) :
    (Finsupp.sumElim β γ).degree = β.degree + γ.degree := by
  have hsplit : Finsupp.sumElim β γ = β.mapDomain Sum.inl + γ.mapDomain Sum.inr := by
    ext (x | x) <;> simp [Finsupp.mapDomain_apply_of_injective Sum.inl_injective,
      Finsupp.mapDomain_apply_of_injective Sum.inr_injective, Finsupp.mapDomain_of_notMem_range]
  rw [hsplit, map_add, Finsupp.degree_mapDomain, Finsupp.degree_mapDomain]

theorem sumAlgEquivLeTotalDegree {R S₁ S₂ : Type} [CommSemiring R]
    (V : MvPolynomial (S₁ ⊕ S₂) R)
    (β : S₁ →₀ ℕ) : ((sumAlgEquiv R S₁ S₂ V).coeff β).totalDegree ≤ V.totalDegree := by
  refine Finset.sup_le fun γ hγ => ?_
  rw [mem_support_iff, sumAlgEquivEqCoeff] at hγ
  have hle : (Finsupp.sumElim β γ).degree ≤ V.totalDegree := le_totalDegree (mem_support_iff.2 hγ)
  rw [finsuppEqDegree_2] at hle
  change γ.degree ≤ _
  omega

theorem mvPolynomialEqZero_11 {π ι : Type} (Q : MvPolynomial (π ⊕ ι) ℤ) (m : ι →₀ ℕ) (i : ι)
    (hm : Q.totalDegree < m i) : (mvPolynomialInProof_202 Q).coeff m = 0 := by
  ext γ
  have key : (rename Sum.swap Q).coeff (Finsupp.sumElim m γ) = 0 := by
    by_contra h
    have h1 : (Finsupp.sumElim m γ).degree ≤ (rename Sum.swap Q).totalDegree :=
        le_totalDegree (mem_support_iff.2 h)
    have h2 := totalDegree_rename_le Sum.swap Q
    have h3 := Finsupp.le_degree (Sum.inl i) (Finsupp.sumElim m γ)
    simp only [Finsupp.sumElim_apply, Sum.elim_inl] at h3
    omega
  simpa [mvPolynomialInProof_202, BallEtaleSizedIteratesData.MvPolynomialBoundedDegreeCondition.sumAlgEquivEqCoeff] using key

theorem boundedDegreeMvPolynomial_12 {π ι : Type} {g : ℕ} {Q : MvPolynomial (π ⊕ ι) ℤ}
    (hQ : Bounded g Q)
    (m : ι →₀ ℕ) : Bounded g ((mvPolynomialInProof_202 Q).coeff m) :=
  BallEtaleSizedIteratesData.MvPolynomialBoundedDegreeCondition.boundedDegreeSumAlgEquiv (BallEtaleSizedIteratesData.MvPolynomialBoundedDegreeCondition.boundedDegreeRename hQ _) m

def matrixMvPolynomial_11 {ι F : Type} [CommRing F] (T : Finset ι) (q : ι → MvPolynomial ι F) :
    Matrix {i // i ∉ T} {i // i ∉ T} (MvPolynomial ι F) :=
  Matrix.of fun i j => pderiv (j : ι) (q i)

theorem sumIdentity_39 {ι F : Type} [Fintype ι] [DecidableEq ι] [AddCommMonoid F] (T : Finset ι)
    (f : ι → F) (hf : ∀ l ∈ T, f l = 0) : ∑ l, f l = ∑ j : {i // i ∉ T}, f j := by
  rw [← Fintype.sum_subtype_add_sum_subtype (fun l => l ∈ T) f]
  simp [hf]

theorem aevalNeZero_27 {ι F : Type} [Fintype ι] [DecidableEq ι] [Field F] (T : Finset ι)
    (q : ι → MvPolynomial ι F) (x : ι → F) (hx : AevalPderivCondition T q x) :
        aeval x (matrixMvPolynomial_11 T q).det ≠ 0 := by
  intro hdetImpl
  set M := (matrixMvPolynomial_11 T q).map (aeval x) with hM
  have hMdet : M.det = 0 := by
    rw [← hdetImpl, hM]
    exact (AlgHom.map_det (aeval x) _).symm
  obtain ⟨v, hv0Impl, hvImpl⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hMdet
  let w : ι → F := fun l => if h : l ∈ T then 0 else v ⟨l, h⟩
  have hw : w = 0 := by
    refine hx.2 w (fun l hl => by simp [w, hl]) fun i hi => ?_
    rw [sumIdentity_39 T _ fun l hl => by simp [w, hl]]
    have hviImpl := congrFun hvImpl ⟨i, hi⟩
    simp only [Matrix.mulVec, dotProduct, hM, Matrix.map_apply, matrixMvPolynomial_11, Matrix.of_apply,
      Pi.zero_apply] at hviImpl
    rw [← hviImpl]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp [w, j.2, mul_comm]
  refine hv0Impl (funext fun j => ?_)
  have := congrFun hw j
  simpa [w, j.2] using this

theorem derivationEqDet {ι F : Type} [Fintype ι] [DecidableEq ι] [Field F] (T : Finset ι)
    (q : ι → MvPolynomial ι F) : ∃ D : {i // i ∉ T} →
      Derivation ℤ (MvPolynomial ι F) (MvPolynomial ι F), ∀ k j : {i // i ∉ T}, D k (q j) = if k =
          j then (matrixMvPolynomial_11 T q).det else 0 := by
  refine ⟨fun k => ∑ l, (matrixMvPolynomial_11 T q).adjugate l k • (pderiv (l : ι)).restrictScalars ℤ,
      fun k j => ?_⟩
  have h := congrFun (congrFun (Matrix.mul_adjugate (matrixMvPolynomial_11 T q)) j) k
  rw [Matrix.mul_apply, Matrix.smul_apply, Matrix.one_apply] at h
  change (∑ l, (matrixMvPolynomial_11 T q).adjugate l k • (pderiv (l : ι)).restrictScalars ℤ) (q j) = _
  rw [← Derivation.coeFnAddMonoidHom_apply, map_sum, Finset.sum_apply]
  by_cases hkj : k = j
  · subst hkj
    simpa [matrixMvPolynomial_11, mul_comm] using h
  · simpa [matrixMvPolynomial_11, mul_comm, hkj, Ne.symm hkj] using h

theorem evalEqAeval_2 {N R ι F : Type} [CommRing F] (z : N → MvPolynomial ι F) (e : R → ι)
    (W : MvPolynomial (N ⊕ R) F) :
    eval z (map (rename e).toRingHom (sumAlgEquiv F N R W)) =
        aeval (Sum.elim z fun r => X (e r)) W := by
  induction W using MvPolynomial.induction_on with
  | C a => simp
  | add P Q hP hQ => simp only [map_add, hP, hQ]
  | mul_X P n hP =>
    simp only [map_mul, hP]
    congr 1
    rcases n with n | r <;> simp

def kindInProof {κ : Type} [Fintype κ] [DecidableEq κ] {D : ℕ} (β : κ → Fin (D + 1)) : κ →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm fun j => (β j : ℕ)

theorem injectiveInProof_65 {κ : Type} [Fintype κ] [DecidableEq κ] {D : ℕ} :
    Function.Injective (kindInProof : (κ → Fin (D + 1)) → κ →₀ ℕ) := fun β β' h =>
  funext fun j => Fin.ext (by simpa [kindInProof] using DFunLike.congr_fun h j)

def mvPolynomialInProof_203 {κ F : Type} [Fintype κ] [DecidableEq κ] [CommSemiring F] {D : ℕ}
    (a : (κ → Fin (D + 1)) → F) :
    MvPolynomial κ F :=
  ∑ β, monomial (kindInProof β) (a β)

theorem mvPolynomialIdentity_121 {κ F : Type} [Fintype κ] [DecidableEq κ] [CommSemiring F] {D : ℕ}
    (a : (κ → Fin (D + 1)) → F)
    (β : κ → Fin (D + 1)) : (mvPolynomialInProof_203 a).coeff (kindInProof β) = a β := by
  classical
  rw [mvPolynomialInProof_203, coeff_sum, Finset.sum_eq_single β]
  · simp
  · intro β' _ hβ'
    rw [coeff_monomial]
    exact ite_eq_right_iff.2 fun h => absurd (injectiveInProof_65 h) hβ'
  · simp

theorem mvPolynomialIdentity_285 {κ F : Type} [Fintype κ] [DecidableEq κ] [CommSemiring F] {D : ℕ}
    (a : (κ → Fin (D + 1)) → F)
    (α : κ →₀ ℕ) : (mvPolynomialInProof_203 a).coeff α = 0 ∨ ∃ β, (mvPolynomialInProof_203 a).coeff α = a β := by
  classical
  by_cases h : ∃ β : κ → Fin (D + 1), kindInProof β = α
  · obtain ⟨β, rfl⟩ := h
    exact .inr ⟨β, mvPolynomialIdentity_121 a β⟩
  · refine .inl ?_
    rw [mvPolynomialInProof_203, coeff_sum]
    exact Finset.sum_eq_zero fun β _ => by
      rw [coeff_monomial]
      exact ite_eq_right_iff.2 fun h' => (h ⟨β, h'⟩).elim

theorem mvPolynomialLeCard_7 {κ F : Type} [Fintype κ] [DecidableEq κ] [CommSemiring F] {D : ℕ}
    (a : (κ → Fin (D + 1)) → F) : (mvPolynomialInProof_203 a).totalDegree ≤ card κ * D := by
  classical
  refine (totalDegree_finsetSum _ _).trans
      (Finset.sup_le fun β _ => (totalDegree_monomial_le _ _).trans ?_)
  rw [Finsupp.sum_fintype _ _ (fun _ => rfl)]
  calc ∑ j, (kindInProof β) j = ∑ j, (β j : ℕ) := by simp [kindInProof]
    _ ≤ ∑ _j : κ, D := Finset.sum_le_sum fun j _ => Nat.lt_succ_iff.1 (β j).2
    _ = card κ * D := by simp

theorem aevalEqSum_2 {κ F A : Type} [Fintype κ] [DecidableEq κ] [CommRing F] [CommRing A]
    [Algebra F A] {D : ℕ}
    (a : (κ → Fin (D + 1)) → F) (v : κ → A) :
    aeval v (mvPolynomialInProof_203 a) = ∑ β, a β • ∏ j, v j ^ (β j : ℕ) := by
  simp [mvPolynomialInProof_203, aeval_monomial, Finsupp.prod_fintype, kindInProof, Algebra.smul_def]

theorem mvPolynomialNeZero_9 {κ F : Type} [Fintype κ] [DecidableEq κ] [CommSemiring F] {D : ℕ}
    {a : (κ → Fin (D + 1)) → F}
    (ha : a ≠ 0) : mvPolynomialInProof_203 a ≠ 0 := by
  obtain ⟨β, hβ⟩ := Function.ne_iff.1 ha
  intro h
  have hc := mvPolynomialIdentity_121 a β
  rw [h] at hc
  exact hβ (by simpa using hc.symm)

def fieldEqRange {π ι : Type} (T : Finset ι) (ρ : ι → MvPolynomial (π ⊕ ι) ℤ) (l : ι) :
    {i // i ∉ T} ⊕ Option T → MvPolynomial (π ⊕ ι) ℤ
  | .inl i => ρ i
  | .inr o => X (.inr (o.elim l Subtype.val))

def mvPolynomialInProof_671 {π ι : Type} [Fintype ι] [DecidableEq ι] (T : Finset ι)
    (ρ : ι → MvPolynomial (π ⊕ ι) ℤ) (l : ι) {D : ℕ}
    (β : {i // i ∉ T} ⊕ Option T → Fin (D + 1)) : MvPolynomial (π ⊕ ι) ℤ :=
  ∏ j, fieldEqRange T ρ l j ^ (β j : ℕ)

theorem boundedDegreeNotMemMvPolynomial_2 {π ι : Type} [Fintype ι] [DecidableEq ι] (T : Finset ι)
    (ρ : ι → MvPolynomial (π ⊕ ι) ℤ) (l : ι) {g D : ℕ} (hg : 1 ≤ g) (hρ : ∀ i, Bounded g (ρ i))
    (β : {i // i ∉ T} ⊕ Option T → Fin (D + 1)) :
    Bounded (card ({i // i ∉ T} ⊕ Option T) * (D * g)) (mvPolynomialInProof_671 T ρ l β) := by
  have hgen : ∀ j, Bounded g (fieldEqRange T ρ l j) := by
    rintro (i | o)
    · exact hρ i
    · exact BallEtaleSizedIteratesData.MvPolynomialBoundedDegreeCondition.boundedDegree hg (BallEtaleSizedIteratesData.MvPolynomialBoundedDegreeCondition.boundedDegreeMvPolynomial _)
  have := BallEtaleSizedIteratesData.MvPolynomialBoundedDegreeCondition.boundedDegreeMembership_3 Finset.univ
      (fun j => fieldEqRange T ρ l j ^ (β j : ℕ)) fun j _ =>
    BallEtaleSizedIteratesData.MvPolynomialBoundedDegreeCondition.boundedDegree (Nat.mul_le_mul_right g (Nat.lt_succ_iff.1 (β j).2))
      (BallEtaleSizedIteratesData.MvPolynomialBoundedDegreeCondition.boundedDegree_4 (hgen j) (β j : ℕ))
  simpa [mvPolynomialInProof_671] using this

theorem mvPolynomialEqElim_2 {π ι F : Type} [Fintype ι] [DecidableEq ι] [CommRing F] (p : π → F)
    (T : Finset ι)
    (ρ : ι → MvPolynomial (π ⊕ ι) ℤ) (l : ι) {D : ℕ} (β : {i // i ∉ T} ⊕ Option T → Fin (D + 1)) :
    subst p (mvPolynomialInProof_671 T ρ l β) = ∏ j, Sum.elim (fun i : {i // i ∉ T} => subst p (ρ i))
      (fun o : Option T => X (o.elim l Subtype.val)) j ^ (β j : ℕ) := by
  simp only [subst, mvPolynomialInProof_671, map_prod, map_pow]
  refine Finset.prod_congr rfl fun j _ => ?_
  rcases j with i | o <;> simp [fieldEqRange]

theorem actionEqY {ι E F : Type} [Fintype ι] [DecidableEq ι] [Fintype E] [Field F]
    (ε : E → MvPolynomial ι F)
    (n : ℕ) (hε : ∀ β (m : ι →₀ ℕ) i, n < m i → (ε β).coeff m = 0)
    (hcard : card (ι → Fin (n + 1)) < card E) :
    ∃ a : E → F, a ≠ 0 ∧ ∑ β, a β • ε β = 0 := by
  classical
  set M : Matrix (ι → Fin (n + 1)) E F := Matrix.of fun m β => (ε β).coeff (kindInProof m)
  have hkerImpl : LinearMap.ker M.mulVecLin ≠ ⊥ :=
    LinearMap.ker_ne_bot_of_finrank_lt (by simpa [Module.finrank_fintype_fun_eq_card] using hcard)
  obtain ⟨a, ha, ha0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hkerImpl
  refine ⟨a, ha0, ?_⟩
  ext m
  rw [coeff_sum]
  refine (?_ : _ = (0 : F)).trans (by simp)
  by_cases hm : ∀ i, m i ≤ n
  · have hme : m = kindInProof fun i => (⟨m i, Nat.lt_succ_of_le (hm i)⟩ : Fin (n + 1)) := by
      ext i; simp [kindInProof]
    have := congrFun (LinearMap.mem_ker.1 ha) fun i => ⟨m i, Nat.lt_succ_of_le (hm i)⟩
    rw [hme]
    simpa [M, Matrix.mulVec, dotProduct, mul_comm] using this
  · simp only [not_forall, not_le] at hm
    obtain ⟨i, hi⟩ := hm
    exact Finset.sum_eq_zero fun β _ => by rw [coeff_smul, hε β m i hi, smul_zero]

theorem valueNonneg_2 {F : Type} [Field F] [NumberField F] (y : F) : 0 ≤ ht y :=
  div_nonneg (Height.zero_le_logHeight₁ y) (Nat.cast_nonneg _)

theorem valueEqZero_19 {F : Type} [Field F] [NumberField F] : ht (0 : F) = 0 := by
  simp [ht]

theorem cardGtElim_2 {π ι F : Type} [Fintype ι] [DecidableEq ι] [Field F] [NumberField F]
    (p : π → F)
    (T : Finset ι) (ρ : ι → MvPolynomial (π ⊕ ι) ℤ) (x : ι → F) (l : ι) {D : ℕ}
    (a : ({i // i ∉ T} ⊕ Option T → Fin (D + 1)) → F) (r : ℝ)
    (hx : AevalPderivCondition T (fun i => subst p (ρ i)) x)
    (ha : a ≠ 0) (hr : ∀ β, ht (a β) ≤ r) (hr0 : 0 ≤ r)
    (hsum : ∑ β, a β • subst p (mvPolynomialInProof_671 T ρ l β) = 0) :
    MvPolynomialTotalDegreeCondition_4 (card ({i // i ∉ T} ⊕ Option T) * D) r
        fun o : Option T => o.elim (x l) fun t =>
        x t := by
  set q : ι → MvPolynomial ι F := fun i => subst p (ρ i) with hq
  set e : Option T → ι := fun o => o.elim l Subtype.val with he
  set W := mvPolynomialInProof_203 a with hWdef
  have hW : aeval (Sum.elim (fun j : {i // i ∉ T} => q j) fun o => X (e o)) W = 0 := by
    rw [hWdef, aevalEqSum_2, ← hsum]
    refine Finset.sum_congr rfl fun β _ => ?_
    rw [mvPolynomialEqElim_2]
  set W' := sumAlgEquiv F {i // i ∉ T} (Option T) W with hW'
  have hNeInProof : W' ≠ 0 := fun h => mvPolynomialNeZero_9 ha
      ((sumAlgEquiv F _ _).injective (h.trans (map_zero _).symm))
  obtain ⟨β, hβ, hminImpl⟩ := W'.support.exists_min_image Finsupp.degree (support_nonempty.2 hNeInProof)
  obtain ⟨KillKillData, hDr⟩ := derivationEqDet T q
  have key := JacobianCriterionHeights.BallEtaleSizedIteratesData.CardNatAbsCondition.absurdMemSupportIff (MvPolynomial ι F) F {i // i ∉ T}
    (aeval x).toRingHom (fun j => q j) (matrixMvPolynomial_11 T q).det KillKillData (map (rename e).toRingHom W') β
    (fun j => hx.1 j j.2) (aevalNeZero_27 T q x hx) hDr
    (by rw [hW', evalEqAeval_2]; exact hW)
        (fun β' hβ' => hminImpl β' (support_map_subset _ _ hβ'))
  refine ⟨W'.coeff β, mem_support_iff.1 hβ, ?_, fun α => ?_, ?_⟩
  · exact (sumAlgEquivLeTotalDegree W β).trans (mvPolynomialLeCard_7 a)
  · rw [hW', sumAlgEquivEqCoeff]
    rcases mvPolynomialIdentity_285 a (Finsupp.sumElim β α) with h | ⟨β', h⟩
    · rw [h, valueEqZero_19]; exact hr0
    · rw [h]; exact hr β'
  · rw [coeff_map] at key
    change aeval x (rename e (W'.coeff β)) = 0 at key
    rw [aeval_rename] at key
    have hptImpl : (fun o : Option T => o.elim (x l) fun t => x t) = x ∘ e := by
      funext o
      cases o <;> rfl
    rw [← coe_aeval_eq_eval, hptImpl]
    exact key

end LiftCondition_6
open LiftCondition_6 in
theorem hcardCardPosIff_2 : LiftCondition_6 := by
  classical
  intro G G' hL hK g F π ι _ _ _ _ p T ρ x hcard hρ hx l
  have hG := hL.1
  have hg1 : 1 ≤ g := (Fintype.card_pos_iff.2 ⟨l⟩).trans_le hcard
  have hJImpl : card ({i // i ∉ T} ⊕ Option T) = card ι + 1 := by
    simp only [Fintype.card_sum, Fintype.card_option, Fintype.card_subtype_compl, Fintype.card_coe]
    have := T.card_le_univ
    omega
  set subringInProof_20 := card ({i // i ∉ T} ⊕ Option T) with hcJ
  set D := (subringInProof_20 * g + 1) ^ card ι with hD
  set n := subringInProof_20 * (D * g) with hn
  have hbdImpl : ∀ β : {i // i ∉ T} ⊕ Option T → Fin (D + 1), Bounded n (mvPolynomialInProof_671 T ρ l β) :=
    fun β => boundedDegreeNotMemMvPolynomial_2 T ρ l hg1 hρ β
  set A : (ι →₀ ℕ) → ({i // i ∉ T} ⊕ Option T → Fin (D + 1)) → MvPolynomial π ℤ :=
    fun m β => (mvPolynomialInProof_202 (mvPolynomialInProof_671 T ρ l β)).coeff m with hA
  have hAevalEqMvPolynomial_3 : ∀ m β, aeval p (A m β) = (subst p (mvPolynomialInProof_671 T ρ l β)).coeff m :=
    fun m β => (coeffEqAeval_2 _ _ _).symm
  have hcountImpl : card (ι → Fin (n + 1)) < card ({i // i ∉ T} ⊕ Option T → Fin (D + 1)) := by
    simp only [Fintype.card_fun, Fintype.card_fin]
    have hle : n + 1 ≤ (subringInProof_20 * g + 1) * (D + 1) := by
      calc n + 1 ≤ subringInProof_20 * (D * g) + (subringInProof_20 * g + D + 1) := by omega
        _ = (subringInProof_20 * g + 1) * (D + 1) := by ring
    calc (n + 1) ^ card ι ≤ ((subringInProof_20 * g + 1) * (D + 1)) ^ card ι := Nat.pow_le_pow_left hle _
      _ = D * (D + 1) ^ card ι := by rw [mul_pow]
      _ < (D + 1) * (D + 1) ^ card ι := Nat.mul_lt_mul_of_pos_right (Nat.lt_succ_self D)
          (by positivity)
      _ = (D + 1) ^ subringInProof_20 := by rw [hJImpl, pow_succ']
  obtain ⟨a₀, ha₀, hInfinitePlaceEqLog⟩ := actionEqY (fun β => subst p (mvPolynomialInProof_671 T ρ l β)) n
    (fun β m i hi => by rw [coeffEqAeval_2, mvPolynomialEqZero_11 _ m i ((hbdImpl β).1.trans_lt hi),
                          map_zero])
    hcountImpl
  have hex : ∃ a : ({i // i ∉ T} ⊕ Option T → Fin (D + 1)) → F, a ≠ 0 ∧
      ∀ m, ∑ β, aeval p (A m β) * a β = 0 := by
    refine ⟨a₀, ha₀, fun m => ?_⟩
    have := congrArg (fun P : MvPolynomial ι F => P.coeff m) hInfinitePlaceEqLog
    rw [coeff_sum] at this
    have h0 : (0 : MvPolynomial ι F).coeff m = 0 := by simp
    rw [h0] at this
    rw [← this]
    exact Finset.sum_congr rfl fun β _ => by rw [coeff_smul, smul_eq_mul, hAevalEqMvPolynomial_3, mul_comm]
  set g₁ := (D + 1) ^ subringInProof_20 + n with hg₁
  obtain ⟨a, ha, hFinrankIdentity, hAevalIdentity_6⟩ := hK g₁ F π (ι →₀ ℕ) _ p A
    (by simp only [Fintype.card_fun, Fintype.card_fin, hg₁]; convert Nat.le_add_right _ n using 2)
    (fun m β => BallEtaleSizedIteratesData.MvPolynomialBoundedDegreeCondition.boundedDegree (by omega) (boundedDegreeMvPolynomial_12 (hbdImpl β) m)) hex
  have hsum : ∑ β, a β • subst p (mvPolynomialInProof_671 T ρ l β) = 0 := by
    ext m
    rw [coeff_sum]
    refine (?_ : _ = (0 : F)).trans (by simp)
    rw [← hAevalIdentity_6 m]
    exact Finset.sum_congr rfl fun β _ => by rw [coeff_smul, smul_eq_mul, hAevalEqMvPolynomial_3, mul_comm]
  have hr0 : (0 : ℝ) ≤ 1 + ∑ k, ht (p k) :=
    add_nonneg zero_le_one (Finset.sum_nonneg fun k _ => valueNonneg_2 (p k))
  obtain ⟨H, hH0, coeffInProof_60, hSumElim_2, hSumElim⟩ :=
    cardGtElim_2 p T ρ x l a _ hx ha hFinrankIdentity (mul_nonneg (Nat.cast_nonneg _) hr0) hsum
  have hSubringEqBy_5 : subringInProof_20 ≤ G^[1] g := by
    rw [hJImpl]
    exact hG.add_memInProof (i := 0) hcard hg1
  have h4 : D ≤ G^[4] g :=
    hG.derivIdealSheafIterate_pow_le (hG.add_memInProof (hG.mulLeMax hSubringEqBy_5 (hG.bLePow 1 g)) (hG.up (i := 0) hg1 (by norm_num)))
      (hG.up (i := 0) hcard (by norm_num))
  have h5 : D + 1 ≤ G^[5] g := hG.add_memInProof h4 (hG.up (i := 0) hg1 (by norm_num))
  have h7 : g₁ ≤ G^[7] g :=
    hG.add_memInProof (hG.derivIdealSheafIterate_pow_le h5 (hG.up hSubringEqBy_5 (by norm_num)))
      (hG.mulLeMax (hG.up hSubringEqBy_5 (by norm_num)) (hG.mulLeMax h4 (hG.bLePow 4 g)))
  have hlev : G g₁ ≤ G' g := hL.le (hG.powBoundInProof_4 h7) (by norm_num)
  have hdegImpl : subringInProof_20 * D ≤ G' g := hL.le (hG.mulLeMax (hG.up hSubringEqBy_5 (by norm_num)) h4) (by norm_num)
  exact ⟨H, hH0, coeffInProof_60.trans hdegImpl,
    fun α => (hSumElim_2 α).trans (mul_le_mul_of_nonneg_right (by exact_mod_cast hlev) hr0), hSumElim⟩

end ExplicitBounds.JacobianCriterionHeights.TopologicalSpaceENNRealCondition
