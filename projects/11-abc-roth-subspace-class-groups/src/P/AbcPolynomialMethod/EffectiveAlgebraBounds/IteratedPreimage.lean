import P.AbcPolynomialMethod.TangentProximityBounds.ArithmeticCondition
import P.AbcPolynomialMethod.TangentProximityBounds.MvPolynomial

section

noncomputable section
namespace ExplicitBounds.NumberFieldAbc.GrowthSteps
open Arithmetic Arithmetic.V MvPolynomial Arithmetic.V.EffectiveForm
open Fintype (card)

namespace CharZeroMvPolynomialCondition_4

def matrixMvPolynomial_11 {ι κ : Type} [CommRing κ] (T : Finset ι) (q : ι → MvPolynomial ι κ) :
    Matrix {i // i ∉ T} {i // i ∉ T} (MvPolynomial ι κ) :=
  Matrix.of fun i j => pderiv (j : ι) (q i)

theorem derivationEqDet {ι κ : Type} [Fintype ι] [DecidableEq ι] [Field κ] (T : Finset ι)
    (q : ι → MvPolynomial ι κ) :
    ∃ D : {i // i ∉ T} → Derivation ℤ (MvPolynomial ι κ) (MvPolynomial ι κ),
      ∀ k j : {i // i ∉ T}, D k (q j) = if k = j then (matrixMvPolynomial_11 T q).det else 0 := by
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

theorem aevalNeZero_10 {ι κ K : Type} [Fintype ι] [DecidableEq ι] [Field κ] [Field K]
    [Algebra κ K]
    (T : Finset ι) (q : ι → MvPolynomial ι κ) (x : ι → K) (hx : AevalPderivCondition T q x) :
    aeval x (matrixMvPolynomial_11 T q).det ≠ 0 := by
  intro hdetImpl
  set M := (matrixMvPolynomial_11 T q).map (aeval x) with hM
  have hMdet : M.det = 0 := by
    rw [← hdetImpl, hM]
    exact (AlgHom.map_det (aeval x) _).symm
  obtain ⟨v, hv0Impl, hvImpl⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hMdet
  let w : ι → K := fun l => if h : l ∈ T then 0 else v ⟨l, h⟩
  have hw : w = 0 := by
    refine hx.2 w (fun l hl => by simp [w, hl]) fun i hi => ?_
    rw [JacobianCriterionHeights.TopologicalSpaceENNRealCondition.LiftCondition_6.sumIdentity_39 T _ fun l hl => by simp [w, hl]]
    have hviImpl := congrFun hvImpl ⟨i, hi⟩
    simp only [Matrix.mulVec, dotProduct, hM, Matrix.map_apply, matrixMvPolynomial_11, Matrix.of_apply,
      Pi.zero_apply] at hviImpl
    rw [← hviImpl]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp [w, j.2, mul_comm]
  refine hv0Impl (funext fun j => ?_)
  have := congrFun hw j
  simpa [w, j.2] using this

def iteratedPreimage {π ι : Type} (T : Finset ι) (ρ : ι → MvPolynomial (π ⊕ ι) ℤ)
    (h : MvPolynomial (π ⊕ ι) ℤ) :
    {i // i ∉ T} ⊕ Option T → MvPolynomial (π ⊕ ι) ℤ
  | .inl i => ρ i
  | .inr none => h
  | .inr (some t) => X (.inr t)

def mvPolynomialInProof_417 {π ι : Type} [Fintype ι] [DecidableEq ι] (T : Finset ι)
    (ρ : ι → MvPolynomial (π ⊕ ι) ℤ)
    (h : MvPolynomial (π ⊕ ι) ℤ) {D : ℕ}
    (β : {i // i ∉ T} ⊕ Option T → Fin (D + 1)) : MvPolynomial (π ⊕ ι) ℤ :=
  ∏ j, iteratedPreimage T ρ h j ^ (β j : ℕ)

theorem boundedDegreeNotMemMvPolynomial {π ι : Type} [Fintype ι] [DecidableEq ι] (T : Finset ι)
    (ρ : ι → MvPolynomial (π ⊕ ι) ℤ) (h : MvPolynomial (π ⊕ ι) ℤ) {g D : ℕ} (hg : 1 ≤ g)
    (hρ : ∀ i, Bounded g (ρ i)) (hh : Bounded g h) (β : {i // i ∉ T} ⊕ Option T → Fin (D + 1)) :
    Bounded (card ({i // i ∉ T} ⊕ Option T) * (D * g)) (mvPolynomialInProof_417 T ρ h β) := by
  have hgen : ∀ j, Bounded g (iteratedPreimage T ρ h j) := by
    rintro (i | _ | t)
    · exact hρ i
    · exact hh
    · exact JacobianCriterionHeights.BallEtaleSizedIteratesData.MvPolynomialBoundedDegreeCondition.boundedDegree hg (JacobianCriterionHeights.BallEtaleSizedIteratesData.MvPolynomialBoundedDegreeCondition.boundedDegreeMvPolynomial
        _)
  have := JacobianCriterionHeights.BallEtaleSizedIteratesData.MvPolynomialBoundedDegreeCondition.boundedDegreeMembership_3 Finset.univ
      (fun j => iteratedPreimage T ρ h j ^ (β j : ℕ)) fun j _ =>
    JacobianCriterionHeights.BallEtaleSizedIteratesData.MvPolynomialBoundedDegreeCondition.boundedDegree (Nat.mul_le_mul_right g (Nat.lt_succ_iff.1 (β j).2))
      (JacobianCriterionHeights.BallEtaleSizedIteratesData.MvPolynomialBoundedDegreeCondition.boundedDegree_4 (hgen j) (β j : ℕ))
  simpa [mvPolynomialInProof_417] using this

theorem mvPolynomialEqElim {π ι κ : Type} [Fintype ι] [DecidableEq ι] [CommRing κ] (p : π → κ)
    (T : Finset ι)
    (ρ : ι → MvPolynomial (π ⊕ ι) ℤ) (h : MvPolynomial (π ⊕ ι) ℤ) {D : ℕ}
    (β : {i // i ∉ T} ⊕ Option T → Fin (D + 1)) :
    JacobianCriterionHeights.TopologicalSpaceENNRealCondition.subst p (mvPolynomialInProof_417 T ρ h β) = ∏ j, Sum.elim
        (fun i : {i // i ∉ T} => JacobianCriterionHeights.TopologicalSpaceENNRealCondition.subst p (ρ i))
      (fun o : Option T => o.elim (JacobianCriterionHeights.TopologicalSpaceENNRealCondition.subst p h) fun t => X (t : ι))
          j ^ (β j : ℕ) := by
  simp only [JacobianCriterionHeights.TopologicalSpaceENNRealCondition.subst, mvPolynomialInProof_417, map_prod, map_pow]
  refine Finset.prod_congr rfl fun j _ => ?_
  rcases j with i | _ | t <;> simp [iteratedPreimage]

def hNeBoundedDegree {π J : Type} [Fintype J] [DecidableEq J] {D : ℕ}
    (y : (J → Fin (D + 1)) → MvPolynomial π ℤ) :
    MvPolynomial (π ⊕ J) ℤ :=
  ∑ β, rename Sum.inl (y β) * ∏ j, X (Sum.inr j) ^ (β j : ℕ)

theorem boundedDegreeCard_7 {π J : Type} [Fintype J] [DecidableEq J] {D b : ℕ}
    (y : (J → Fin (D + 1)) → MvPolynomial π ℤ) (hy : ∀ β, Bounded b (y β)) :
    Bounded (b + card J * D + card (J → Fin (D + 1))) (hNeBoundedDegree y) := by
  have hmonImpl : ∀ β : J → Fin (D + 1), Bounded (card J * D) (∏ j, X (Sum.inr j) ^ (β j : ℕ) :
      MvPolynomial (π ⊕ J) ℤ) := by
    intro β
    have := JacobianCriterionHeights.BallEtaleSizedIteratesData.MvPolynomialBoundedDegreeCondition.boundedDegreeMembership_3 (σ := π ⊕ J) Finset.univ
        (fun j => X (Sum.inr j) ^ (β j : ℕ)) fun j _ =>
      JacobianCriterionHeights.BallEtaleSizedIteratesData.MvPolynomialBoundedDegreeCondition.boundedDegree (by simpa using Nat.lt_succ_iff.1 (β j).2)
        (JacobianCriterionHeights.BallEtaleSizedIteratesData.MvPolynomialBoundedDegreeCondition.boundedDegree_4 (JacobianCriterionHeights.BallEtaleSizedIteratesData.MvPolynomialBoundedDegreeCondition.boundedDegreeMvPolynomial (Sum.inr
            j : π ⊕ J)) (β j : ℕ))
    simpa using this
  have := JacobianCriterionHeights.BallEtaleSizedIteratesData.MvPolynomialBoundedDegreeCondition.boundedDegreeMembership_2 Finset.univ
    (fun β => rename Sum.inl (y β) * ∏ j, X (Sum.inr j) ^ (β j : ℕ) :
      (J → Fin (D + 1)) → MvPolynomial (π ⊕ J) ℤ)
    fun β _ => JacobianCriterionHeights.BallEtaleSizedIteratesData.MvPolynomialBoundedDegreeCondition.boundedDegree_3
        (JacobianCriterionHeights.BallEtaleSizedIteratesData.MvPolynomialBoundedDegreeCondition.boundedDegreeRename (hy β) _) (hmonImpl β)
  simpa [hNeBoundedDegree] using this

theorem mvPolynomialIdentity_153 {π J κ : Type} [Fintype J] [DecidableEq J] [CommRing κ] (p : π → κ) {D : ℕ}
    (y : (J → Fin (D + 1)) → MvPolynomial π ℤ) :
    JacobianCriterionHeights.TopologicalSpaceENNRealCondition.subst p (hNeBoundedDegree y) =
        JacobianCriterionHeights.TopologicalSpaceENNRealCondition.LiftCondition_6.mvPolynomialInProof_203 fun β => aeval p (y β) := by
  rw [← aeval_X_left_apply (JacobianCriterionHeights.TopologicalSpaceENNRealCondition.LiftCondition_6.mvPolynomialInProof_203 _),
      JacobianCriterionHeights.TopologicalSpaceENNRealCondition.LiftCondition_6.aevalEqSum_2]
  simp only [hNeBoundedDegree, map_sum, map_mul, map_prod, map_pow, JacobianCriterionHeights.TopologicalSpaceENNRealCondition.subst,
      aeval_rename, aeval_X,
    Function.comp_def, Sum.elim_inl, Sum.elim_inr]
  refine Finset.sum_congr rfl fun β _ => ?_
  rw [Algebra.smul_def]
  congr 1
  exact aeval_algebraMap_apply (MvPolynomial J κ) p (y β)

def zMod_8 {π N O : Type} : π ⊕ (N ⊕ O) → N ⊕ (π ⊕ O) :=
  Sum.elim (fun k => .inr (.inl k)) (Sum.elim .inl fun o => .inr (.inr o))

def mvPolynomialInProof_372 {π N O : Type} (V : MvPolynomial (π ⊕ (N ⊕ O)) ℤ) (β : N →₀ ℕ) :
    MvPolynomial (π ⊕ O) ℤ :=
  (sumAlgEquiv ℤ N (π ⊕ O) (rename zMod_8 V)).coeff β

theorem aevalEqSumAlgEquiv {π N O κ : Type} [CommRing κ] (p : π → κ)
    (V : MvPolynomial (π ⊕ (N ⊕ O)) ℤ) :
    map (aeval (Sum.elim (fun k => C (p k)) X) :
        MvPolynomial (π ⊕ O) ℤ →ₐ[ℤ] MvPolynomial O κ).toRingHom
      (sumAlgEquiv ℤ N (π ⊕ O) (rename zMod_8 V)) = sumAlgEquiv κ N O (JacobianCriterionHeights.TopologicalSpaceENNRealCondition.subst
          p V) := by
  induction V using MvPolynomial.induction_on with
  | C a => simp [JacobianCriterionHeights.TopologicalSpaceENNRealCondition.subst]
  | add P Q hP hQ =>
    simp only [JacobianCriterionHeights.TopologicalSpaceENNRealCondition.subst, map_add] at hP hQ ⊢
    rw [hP, hQ]
  | mul_X P v hP =>
    simp only [JacobianCriterionHeights.TopologicalSpaceENNRealCondition.subst, map_mul] at hP ⊢
    rw [hP]
    congr 1
    rcases v with k | j | o <;> simp [zMod_8]

theorem mvPolynomialEqSumAlgEquiv {π N O κ : Type} [CommRing κ] (p : π → κ)
    (V : MvPolynomial (π ⊕ (N ⊕ O)) ℤ)
    (β : N →₀ ℕ) : JacobianCriterionHeights.TopologicalSpaceENNRealCondition.subst p (mvPolynomialInProof_372 V β) = (sumAlgEquiv κ N O
        (JacobianCriterionHeights.TopologicalSpaceENNRealCondition.subst p V)).coeff β := by
  rw [← aevalEqSumAlgEquiv, coeff_map]
  rfl

theorem evalEqAeval_2 {N R ι κ : Type} [CommRing κ] (z : N → MvPolynomial ι κ)
    (s : R → MvPolynomial ι κ) (W : MvPolynomial (N ⊕ R) κ) :
    eval z (map (aeval s).toRingHom (sumAlgEquiv κ N R W)) = aeval (Sum.elim z s) W := by
  induction W using MvPolynomial.induction_on with
  | C a => simp
  | add P Q hP hQ => simp only [map_add, hP, hQ]
  | mul_X P n hP =>
    simp only [map_mul, hP]
    congr 1
    rcases n with n | r <;> simp

theorem sumAlgEquivNeAeval {ι κ K O : Type} [Fintype ι] [DecidableEq ι] [Field κ] [Field K]
    [CharZero K]
    [Algebra κ K] (T : Finset ι) (q : ι → MvPolynomial ι κ) (x : ι → K) (s : O → MvPolynomial ι κ)
    (hx : AevalPderivCondition T q x) (W : MvPolynomial ({i // i ∉ T} ⊕ O) κ) (hPolynomialGtAlgebraMap : W ≠ 0)
    (hW : aeval (Sum.elim (fun j : {i // i ∉ T} => q j) s) W = 0) :
    ∃ β, (sumAlgEquiv κ _ O W).coeff β ≠ 0 ∧
      aeval (fun o => aeval x (s o)) ((sumAlgEquiv κ _ O W).coeff β) = 0 := by
  set W' := sumAlgEquiv κ {i // i ∉ T} O W with hW'
  have hNeInProof : W' ≠ 0 := fun h => hPolynomialGtAlgebraMap ((sumAlgEquiv κ _ _).injective (h.trans (map_zero _).symm))
  obtain ⟨β, hβ, hminImpl⟩ := W'.support.exists_min_image Finsupp.degree (support_nonempty.2 hNeInProof)
  obtain ⟨KillKillData, hDr⟩ := derivationEqDet T q
  have key := JacobianCriterionHeights.BallEtaleSizedIteratesData.CardNatAbsCondition.absurdMemSupportIff (MvPolynomial ι κ) K {i // i ∉ T}
    (aeval x).toRingHom (fun j => q j) (matrixMvPolynomial_11 T q).det KillKillData (map (aeval s).toRingHom W') β
    (fun j => hx.1 j j.2) (aevalNeZero_10 T q x hx) hDr
    (by rw [hW', evalEqAeval_2]; exact hW)
        (fun β' hβ' => hminImpl β' (support_map_subset _ _ hβ'))
  refine ⟨β, mem_support_iff.1 hβ, ?_⟩
  rw [coeff_map] at key
  change aeval x (aeval s (W'.coeff β)) = 0 at key
  rw [← AlgHom.comp_apply, comp_aeval] at key
  exact key

theorem cardLePow {a g m D : ℕ} {G G' : ℕ → ℕ} (hS : MatrixTranslateIsSymmPhaseCases a G G') (hm : m ≤ 2 * a)
    (hD : D = ((m + 1) * (g + 1) + 1) ^ m) :
    G ((D + 1) ^ (m + 1) + (m + 1) * (D * (g + 1))) + (m + 1) * D + (D + 1) ^ (m + 1) ≤ G' g := by
  obtain ⟨⟨hmono, hcastInProof⟩, hitImpl⟩ := hS
  have hpowImpl : ∀ b x e, x ≤ a + b + 2 → e ≤ (a + 10) ^ 2 → x ^ e ≤ G b := fun b x e hx he =>
    ((Nat.pow_le_pow_left hx e).trans (Nat.pow_le_pow_right (by omega) he)).trans (hcastInProof b)
  have hself : ∀ b, 2 * b + 2 ≤ G b := fun b => by
    have := hpowImpl b (a + b + 2) 2 le_rfl (by nlinarith)
    nlinarith
  have hL2 : (m + 1) * (g + 1) + 1 ≤ (a + g + 2) ^ 2 := by
    have : (m + 1) * (g + 1) ≤ (2 * a + 1) * (g + 1) := Nat.mul_le_mul_right _ (by omega)
    nlinarith
  have hclosedInProof_2 : D ≤ G g := by
    rw [hD]
    calc ((m + 1) * (g + 1) + 1) ^ m ≤ ((a + g + 2) ^ 2) ^ m := Nat.pow_le_pow_left hL2 m
      _ = (a + g + 2) ^ (2 * m) := by rw [← pow_mul]
      _ ≤ G g := hpowImpl g _ _ le_rfl (by nlinarith)
  have hM1 : a + g + 2 ≤ G g := by simpa using hpowImpl g (a + g + 2) 1 le_rfl (by nlinarith)
  set M := G g with hM
  set L := a + M + 2 with hL
  have hD1 : D + 1 ≤ L := by omega
  have hm1 : m + 1 ≤ L := by omega
  have hg1 : g + 1 ≤ L := by omega
  have h1 : (D + 1) ^ (m + 1) ≤ L ^ (2 * a + 1) :=
    (Nat.pow_le_pow_left hD1 _).trans (Nat.pow_le_pow_right (by omega) (by omega))
  have h2 : (m + 1) * (D * (g + 1)) ≤ L ^ 3 := by
    calc (m + 1) * (D * (g + 1)) ≤ L * (L * L) := Nat.mul_le_mul hm1 (Nat.mul_le_mul (by omega) hg1)
      _ = L ^ 3 := by ring
  have h3 : L ^ (2 * a + 1) + L ^ 3 ≤ L ^ (2 * a + 4) := by
    have hA : L ^ (2 * a + 1) ≤ L ^ (2 * a + 3) := Nat.pow_le_pow_right (by omega) (by omega)
    have hB : L ^ 3 ≤ L ^ (2 * a + 3) := Nat.pow_le_pow_right (by omega) (by omega)
    calc L ^ (2 * a + 1) + L ^ 3 ≤ 2 * L ^ (2 * a + 3) := by omega
      _ ≤ L * L ^ (2 * a + 3) := Nat.mul_le_mul_right _ (by omega)
      _ = L ^ (2 * a + 4) := by ring
  have hg₁ : (D + 1) ^ (m + 1) + (m + 1) * (D * (g + 1)) ≤ G M :=
    ((Nat.add_le_add h1 h2).trans h3).trans (hpowImpl M L _ le_rfl (by nlinarith))
  have hGLeMul : G M ≤ G (G M) := by have := hself (G M); omega
  have finsuppSingle_53 : (m + 1) * D ≤ (m + 1) * (D * (g + 1)) :=
      Nat.mul_le_mul_left _ (Nat.le_mul_of_pos_right _ (by omega))
  have h4 : G ((D + 1) ^ (m + 1) + (m + 1) * (D * (g + 1))) + (m + 1) * D + (D + 1) ^ (m + 1) ≤
      G^[4] g := by
    have hG2Impl := hmono hg₁
    have := hself (G (G M))
    change _ ≤ G (G (G M))
    omega
  have hidImpl : id ≤ G := fun b => by have := hself b; simp only [id]; omega
  exact h4.trans ((Function.monotone_iterate_of_id_le hidImpl (show 4 ≤ 9 by norm_num) g).trans (hitImpl g))

end CharZeroMvPolynomialCondition_4

open CharZeroMvPolynomialCondition_4 in
theorem hcardBoundedDegree : LangCondition_4 := by
  classical
  intro a G G' hS hK g κ K π ι _ _ _ _ _ p T ρ h x hcard hρ hh hx
  have hOneBound_25 : ∀ i, Bounded (g + 1) (ρ i) :=
      fun i => JacobianCriterionHeights.BallEtaleSizedIteratesData.MvPolynomialBoundedDegreeCondition.boundedDegree (Nat.le_succ g) (hρ i)
  have hh₀ : Bounded (g + 1) h := JacobianCriterionHeights.BallEtaleSizedIteratesData.MvPolynomialBoundedDegreeCondition.boundedDegree (Nat.le_succ g) hh
  have hJImpl : card ({i // i ∉ T} ⊕ Option T) = card ι + 1 := by
    simp only [Fintype.card_sum, Fintype.card_option, Fintype.card_subtype_compl, Fintype.card_coe]
    have := T.card_le_univ
    omega
  set D := ((card ι + 1) * (g + 1) + 1) ^ card ι with hD
  set n := (card ι + 1) * (D * (g + 1)) with hn
  have hbdImpl : ∀ β : {i // i ∉ T} ⊕ Option T → Fin (D + 1), Bounded n (mvPolynomialInProof_417 T ρ h β) :=
      fun β => by
    simpa [hJImpl] using boundedDegreeNotMemMvPolynomial T ρ h (Nat.le_add_left 1 g) hOneBound_25 hh₀ β
  set A : (ι →₀ ℕ) → ({i // i ∉ T} ⊕ Option T → Fin (D + 1)) → MvPolynomial π ℤ :=
    fun m β => (JacobianCriterionHeights.TopologicalSpaceENNRealCondition.LiftCondition_6.mvPolynomialInProof_202 (mvPolynomialInProof_417 T ρ h β)).coeff
        m with hA
  have hAevalEqMvPolynomial_3 : ∀ m β, aeval p (A m β) = (JacobianCriterionHeights.TopologicalSpaceENNRealCondition.subst p (mvPolynomialInProof_417 T ρ h β)).coeff
      m :=
    fun m β => (JacobianCriterionHeights.TopologicalSpaceENNRealCondition.LiftCondition_6.coeffEqAeval_2 _ _ _).symm
  have hcountImpl : card (ι → Fin (n + 1)) < card ({i // i ∉ T} ⊕ Option T → Fin (D + 1)) := by
    simp only [Fintype.card_fun, Fintype.card_fin, hJImpl]
    have hle : n + 1 ≤ ((card ι + 1) * (g + 1) + 1) * (D + 1) := by
      calc n + 1 ≤ (card ι + 1) * (D * (g + 1)) + ((card ι + 1) * (g + 1) + D + 1) := by omega
        _ = ((card ι + 1) * (g + 1) + 1) * (D + 1) := by ring
    calc (n + 1) ^ card ι ≤ (((card ι + 1) * (g + 1) + 1) * (D + 1)) ^ card ι :=
          Nat.pow_le_pow_left hle _
      _ = D * (D + 1) ^ card ι := by rw [mul_pow]
      _ < (D + 1) * (D + 1) ^ card ι := Nat.mul_lt_mul_of_pos_right (Nat.lt_succ_self D)
          (by positivity)
      _ = (D + 1) ^ (card ι + 1) := by rw [pow_succ']
  obtain ⟨a₀, ha₀, hInfinitePlaceEqLog⟩ := JacobianCriterionHeights.TopologicalSpaceENNRealCondition.LiftCondition_6.actionEqY
      (fun β => JacobianCriterionHeights.TopologicalSpaceENNRealCondition.subst p (mvPolynomialInProof_417 T ρ h β)) n
    (fun β m i
        hi => by
          rw [JacobianCriterionHeights.TopologicalSpaceENNRealCondition.LiftCondition_6.coeffEqAeval_2,
              JacobianCriterionHeights.TopologicalSpaceENNRealCondition.LiftCondition_6.mvPolynomialEqZero_11 _ m i
                  ((hbdImpl β).1.trans_lt hi),
                          map_zero])
    hcountImpl
  have hex : ∃ y : ({i // i ∉ T} ⊕ Option T → Fin (D + 1)) → κ, y ≠ 0 ∧
      ∀ m, ∑ β, aeval p (A m β) * y β = 0 := by
    refine ⟨a₀, ha₀, fun m => ?_⟩
    have := congrArg (fun P : MvPolynomial ι κ => P.coeff m) hInfinitePlaceEqLog
    rw [coeff_sum] at this
    have h0 : (0 : MvPolynomial ι κ).coeff m = 0 := by simp
    rw [h0] at this
    rw [← this]
    exact Finset.sum_congr rfl fun β _ => by rw [coeff_smul, smul_eq_mul, hAevalEqMvPolynomial_3, mul_comm]
  obtain ⟨y, hyb, ⟨β₀, hβ₀⟩, hAevalIdentity_6⟩ :=
    hK (card ({i // i ∉ T} ⊕ Option T → Fin (D + 1)) + n) κ π (ι →₀ ℕ) _ p A (Nat.le_add_right _ _)
      (fun m β => JacobianCriterionHeights.BallEtaleSizedIteratesData.MvPolynomialBoundedDegreeCondition.boundedDegree (Nat.le_add_left _ _)
          (JacobianCriterionHeights.TopologicalSpaceENNRealCondition.LiftCondition_6.boundedDegreeMvPolynomial_12 (hbdImpl β) m)) hex
  have hsum : ∑ β, aeval p (y β) • JacobianCriterionHeights.TopologicalSpaceENNRealCondition.subst p (mvPolynomialInProof_417 T ρ h β) = 0 := by
    ext m
    rw [coeff_sum]
    refine (?_ : _ = (0 : κ)).trans (by simp)
    rw [← hAevalIdentity_6 m]
    exact Finset.sum_congr rfl fun β _ => by rw [coeff_smul, smul_eq_mul, hAevalEqMvPolynomial_3, mul_comm]
  have hPolynomialGtAlgebraMap : JacobianCriterionHeights.TopologicalSpaceENNRealCondition.subst p (hNeBoundedDegree y) ≠ 0 := by
    rw [mvPolynomialIdentity_153]
    exact JacobianCriterionHeights.TopologicalSpaceENNRealCondition.LiftCondition_6.mvPolynomialNeZero_9
        fun h0 => hβ₀ (congrFun h0 β₀)
  have hAevalGt_5 : aeval (Sum.elim (fun j : {i // i ∉ T} => JacobianCriterionHeights.TopologicalSpaceENNRealCondition.subst p (ρ j))
      fun o : Option T => o.elim (JacobianCriterionHeights.TopologicalSpaceENNRealCondition.subst p h) fun t =>
          X (t : ι)) (JacobianCriterionHeights.TopologicalSpaceENNRealCondition.subst p (hNeBoundedDegree y)) = 0 := by
    rw [mvPolynomialIdentity_153, JacobianCriterionHeights.TopologicalSpaceENNRealCondition.LiftCondition_6.aevalEqSum_2, ← hsum]
    refine Finset.sum_congr rfl fun β _ => ?_
    rw [mvPolynomialEqElim]
  obtain ⟨β, hH0, hSumElim⟩ := sumAlgEquivNeAeval T
      (fun i => JacobianCriterionHeights.TopologicalSpaceENNRealCondition.subst p (ρ i)) x _ hx _ hPolynomialGtAlgebraMap hAevalGt_5
  refine ⟨mvPolynomialInProof_372 (hNeBoundedDegree y) β, ?_, ?_, ?_⟩
  · have heightLeFinrank := cardLePow hS hcard hD
    have hb := JacobianCriterionHeights.BallEtaleSizedIteratesData.MvPolynomialBoundedDegreeCondition.boundedDegreeSumAlgEquiv
      (JacobianCriterionHeights.BallEtaleSizedIteratesData.MvPolynomialBoundedDegreeCondition.boundedDegreeRename (boundedDegreeCard_7 y hyb) zMod_8) β
    refine JacobianCriterionHeights.BallEtaleSizedIteratesData.MvPolynomialBoundedDegreeCondition.boundedDegree ?_ hb
    simp only [Fintype.card_fun, Fintype.card_fin, hJImpl] at heightLeFinrank ⊢
    exact heightLeFinrank
  · rw [mvPolynomialEqSumAlgEquiv]
    exact hH0
  · have hptImpl :
      (fun o : Option T => o.elim (aeval x (JacobianCriterionHeights.TopologicalSpaceENNRealCondition.subst p h)) fun t => x t) =
        fun o => aeval x (o.elim (JacobianCriterionHeights.TopologicalSpaceENNRealCondition.subst p h) fun t => X (t : ι)) := by
      funext o
      cases o <;> simp
    rw [mvPolynomialEqSumAlgEquiv, hptImpl]
    exact hSumElim

end ExplicitBounds.NumberFieldAbc.GrowthSteps
