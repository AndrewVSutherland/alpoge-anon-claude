module
public import P.EffectiveVojtaInequality.VojtaBoundAssembly.CutOutInWeight

@[expose] public section

noncomputable section
namespace Arithmetic.V.EffectiveForm.PrimeCharPCondition
open AbcStatement MvPolynomial

private def supportCoeff_16 {σ : Type} (P : MvPolynomial σ ℤ) : ℕ :=
  ∑ a ∈ P.support, (P.coeff a).natAbs

private theorem supportCoeffBound_23 {σ : Type} (P Q : MvPolynomial σ ℤ) :
    supportCoeff_16 (P + Q) ≤ supportCoeff_16 P + supportCoeff_16 Q := by
  classical
  unfold supportCoeff_16
  calc ∑ a ∈ (P + Q).support, ((P + Q).coeff a).natAbs
      ≤ ∑ a ∈ P.support ∪ Q.support, ((P + Q).coeff a).natAbs :=
        Finset.sum_le_sum_of_subset support_add
    _ ≤ ∑ a ∈ P.support ∪ Q.support, ((P.coeff a).natAbs + (Q.coeff a).natAbs) :=
        Finset.sum_le_sum fun a _ => by simpa using Int.natAbs_add_le (P.coeff a) (Q.coeff a)
    _ = _ := by
        rw [Finset.sum_add_distrib,
          ← Finset.sum_subset Finset.subset_union_left fun a _ ha => by simp_all,
          ← Finset.sum_subset Finset.subset_union_right fun a _ ha => by simp_all]

private theorem supportCoeffBound_25 {ι σ : Type} (s : Finset ι) (f : ι → MvPolynomial σ ℤ) :
    supportCoeff_16 (∑ i ∈ s, f i) ≤ ∑ i ∈ s, supportCoeff_16 (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [supportCoeff_16]
  | insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi]
    exact (supportCoeffBound_23 _ _).trans (Nat.add_le_add_left ih _)

private theorem supportCoeffLeNatAbs_7 {σ : Type} (s : σ →₀ ℕ) (a : ℤ) :
    supportCoeff_16 (monomial s a) ≤ a.natAbs := by
  classical
  by_cases ha : a = 0
  · simp [supportCoeff_16, ha]
  · simp [supportCoeff_16, support_monomial, ha]

private theorem boundedDegree {σ : Type} {g g' : ℕ} {P : MvPolynomial σ ℤ} (h : g ≤ g')
    (hP : Bounded g P) : Bounded g' P :=
  ⟨hP.1.trans h, hP.2.trans (Nat.pow_le_pow_right two_pos h)⟩

private theorem boundedDegreeRename {σ τ : Type} {g : ℕ} {P : MvPolynomial σ ℤ} (f : σ → τ)
    (hP : Bounded g P) : Bounded g (rename f P) := by
  refine ⟨(totalDegree_rename_le f P).trans hP.1, le_trans ?_ hP.2⟩
  have hsum : rename f P = ∑ d ∈ P.support, monomial (d.mapDomain f) (P.coeff d) := by
    conv_lhs => rw [P.as_sum]
    simp only [map_sum, rename_monomial]
  change supportCoeff_16 (rename f P) ≤ supportCoeff_16 P
  rw [hsum]
  exact (supportCoeffBound_25 _ _).trans (Finset.sum_le_sum fun d _ => supportCoeffLeNatAbs_7 _ _)

private theorem boundedDegreeMvPolynomial_5 {σ : Type} {g : ℕ} {P : MvPolynomial σ ℤ} (hP : Bounded g P)
    (i : σ) : Bounded (2 * g) (pderiv i P) := by
  classical
  have hsum : pderiv i P =
      ∑ d ∈ P.support, monomial (d - Finsupp.single i 1) (P.coeff d * d i) := by
    conv_lhs => rw [P.as_sum]
    simp only [map_sum, pderiv_monomial]
  have hdegImpl : ∀ d ∈ P.support, d.degree ≤ g := fun d hd => (le_totalDegree hd).trans hP.1
  rw [hsum]
  refine ⟨totalDegree_finsetSum_le fun d hd => ?_, ?_⟩
  · exact (totalDegree_monomial_le _ _).trans
      (((Finsupp.degree_mono tsub_le_self).trans (hdegImpl d hd)).trans (by omega))
  · change supportCoeff_16 _ ≤ _
    calc supportCoeff_16 _ ≤ ∑ d ∈ P.support, (P.coeff d).natAbs * g := by
          refine (supportCoeffBound_25 _ _).trans (Finset.sum_le_sum fun d hd => ?_)
          refine (supportCoeffLeNatAbs_7 _ _).trans ?_
          rw [Int.natAbs_mul, Int.natAbs_natCast]
          exact Nat.mul_le_mul_left _ ((Finsupp.le_degree i d).trans (hdegImpl d hd))
      _ = supportCoeff_16 P * g := (Finset.sum_mul ..).symm
      _ ≤ 2 ^ g * 2 ^ g := Nat.mul_le_mul hP.2 g.lt_two_pow_self.le
      _ = 2 ^ (2 * g) := by rw [two_mul, pow_add]

private theorem foldrLeBoundedDegree {σ β : Type} {g : ℕ} {P : MvPolynomial σ ℤ}
    (hP : Bounded g P) (φ : β → σ) (ℓ : List β) :
    Bounded (2 ^ ℓ.length * g) (ℓ.foldr (fun i Q => pderiv (φ i) Q) P) := by
  induction ℓ with
  | nil => simpa using hP
  | cons i ℓ ih =>
    rw [List.foldr_cons, List.length_cons, pow_succ, mul_comm (2 ^ _) 2, mul_assoc]
    exact boundedDegreeMvPolynomial_5 ih _

private theorem leAddRightLeSelfPowLe {G G' : ℕ → ℕ} (hG : Lift G G') (g : ℕ) :
    2 ^ g * (g + 2) ^ (g + 2) ≤ G' g := by
  have h₁ := hG.1.2 g
  have h₂ : 2 ^ g ≤ (g + 2) ^ (g + 2) :=
    (Nat.pow_le_pow_left (by omega) g).trans (Nat.pow_le_pow_right (by omega) (by omega))
  have hle : g ≤ G g := ((Nat.le_self_pow (by omega) (g + 2)).trans' (by omega)).trans h₁
  have hB : G g * G g ≤ G (G g) :=
    calc G g * G g ≤ (G g + 2) ^ 2 := by rw [sq]; exact Nat.mul_le_mul (by omega) (by omega)
      _ ≤ (G g + 2) ^ (G g + 2) := Nat.pow_le_pow_right (by omega) (by omega)
      _ ≤ G (G g) := hG.1.2 _
  have hitImpl : G^[2] g ≤ G^[99] g := hG.1.1.monotone_iterate_of_le_map hle (by norm_num)
  calc 2 ^ g * (g + 2) ^ (g + 2) ≤ G g * G g := Nat.mul_le_mul (h₂.trans h₁) h₁
    _ ≤ G^[2] g := hB
    _ ≤ G' g := hitImpl.trans (hG.2 g)

private theorem aevalEqFoldr {α β F : Type} [Field F] (f : α → F)
    (K : MvPolynomial (β ⊕ α) ℤ) (ℓ : List β) :
    aeval (Sum.elim X (C ∘ f)) (ℓ.foldr (fun i Q => pderiv (Sum.inl i) Q) K) =
      ℓ.foldr (fun i Q => pderiv i Q) (aeval (Sum.elim X (C ∘ f)) K : MvPolynomial β F) := by
  induction ℓ with
  | nil => rfl
  | cons i ℓ ih => rw [List.foldr_cons, List.foldr_cons, aeval_sumElim_pderiv_inl, ih]

private theorem aevalIdentity_67 {α β F : Type} [Field F] (f : α → F) (x : β → F)
    (K : MvPolynomial (β ⊕ α) ℤ) :
    aeval x (aeval (Sum.elim X (C ∘ f)) K : MvPolynomial β F) = aeval (Sum.elim x f) K := by
  rw [← aeval_sumElim (S := F) (T := F)]
  rfl

private theorem aevalEqRename_5 {σ γ F : Type} [Field F] {T : Finset σ} (c : γ → F)
    (D : MvPolynomial (T ⊕ γ) ℤ) :
    aeval (Sum.elim (fun j => C (c j)) X) (rename (Sum.elim (Sum.inr ∘ Subtype.val) Sum.inl) D) =
      rename Subtype.val (aeval (Sum.elim X (C ∘ c)) D : MvPolynomial T F) := by
  induction D using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp only [map_add, hp, hq]
  | mul_X p k h => cases k <;> simp [h]

private theorem aevalIdentity_386 {α β F : Type} [Field F] (f : α → F)
    (K : MvPolynomial (β ⊕ α) ℤ) :
    (aeval (Sum.elim X (C ∘ f)) K : MvPolynomial β F) =
      map (aeval f).toRingHom (sumAlgEquiv ℤ β α K) := by
  induction K using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp only [map_add, hp, hq]
  | mul_X p k h => cases k <;> simp [h]

private theorem sumAlgEquivEqCoeff {S₁ S₂ : Type} (p : MvPolynomial (S₁ ⊕ S₂) ℤ)
    (a : S₁ →₀ ℕ) (b : S₂ →₀ ℕ) :
    ((sumAlgEquiv ℤ S₁ S₂ p).coeff a).coeff b = p.coeff (Finsupp.sumElim a b) := by
  classical
  induction p using MvPolynomial.induction_on' with
  | monomial m c =>
    obtain ⟨m₁, m₂, rfl⟩ : ∃ m₁ m₂, m = Finsupp.sumElim m₁ m₂ :=
      ⟨_, _, (Finsupp.comapDomain_sumElim_comapDomain m).symm⟩
    have key : m₁.sumElim m₂ = a.sumElim b ↔ m₁ = a ∧ m₂ = b := by
      simp [Finsupp.ext_iff, Sum.forall]
    simp only [sumAlgEquiv, AlgEquiv.trans_apply]
    rw [show (monomial _ c : MvPolynomial (S₁ ⊕ S₂) ℤ) = AddMonoidAlgebra.single _ c from rfl]
    simp only [AddMonoidAlgebra.domCongr_single, Finsupp.sumFinsuppAddEquivProdFinsupp_apply,
      Finsupp.comapDomain_inl_sumElim, Finsupp.comapDomain_inr_sumElim,
      AddMonoidAlgebra.curryAlgEquiv_single]
    rw [show (AddMonoidAlgebra.single m₁ (AddMonoidAlgebra.single m₂ c) :
      MvPolynomial S₁ (MvPolynomial S₂ ℤ)) = monomial m₁ (monomial m₂ c) from rfl,
      show (AddMonoidAlgebra.single (m₁.sumElim m₂) c : MvPolynomial (S₁ ⊕ S₂) ℤ) =
        monomial (m₁.sumElim m₂) c from rfl, coeff_monomial, coeff_monomial]
    simp only [key]
    by_cases h₁ : m₁ = a <;> by_cases h₂ : m₂ = b <;> simp [h₁, h₂, coeff_monomial]
  | add p q hp hq => simp [hp, hq]

private theorem finsuppEqDegree_2 {S₁ S₂ : Type} (a : S₁ →₀ ℕ) (b : S₂ →₀ ℕ) :
    (Finsupp.sumElim a b).degree = a.degree + b.degree := by
  change ((Finsupp.sumElim a b).sum fun _ e => e) = (a.sum fun _ e => e) + b.sum fun _ e => e
  rw [Finsupp.sum_sumElim]
  rfl

private theorem aevalLeTotalDegree_19 {α β F : Type} [Field F] (f : α → F)
    (K : MvPolynomial (β ⊕ α) ℤ) :
    (aeval (Sum.elim X (C ∘ f)) K : MvPolynomial β F).totalDegree ≤ K.totalDegree := by
  rw [aevalIdentity_386]
  refine (Finset.sup_mono (support_map_subset _ _)).trans (Finset.sup_le fun b hb => ?_)
  obtain ⟨a, ha⟩ := ne_zero_iff.1 (mem_support_iff.1 hb)
  rw [sumAlgEquivEqCoeff] at ha
  exact ((Nat.le_add_right _ _).trans_eq (finsuppEqDegree_2 b a).symm).trans
    (le_totalDegree (mem_support_iff.2 ha))

private theorem hNeBoundedDegree_2 {α β F : Type} [Field F] {g : ℕ} (f : α → F)
    (K : MvPolynomial (β ⊕ α) ℤ) (hK : K ≠ 0) (hb : Bounded g K)
    (h0 : (aeval (Sum.elim X (C ∘ f)) K : MvPolynomial β F) = 0) :
    ∃ h : MvPolynomial α ℤ, h ≠ 0 ∧ Bounded g h ∧ aeval f h = 0 := by
  classical
  have hQ : sumAlgEquiv ℤ β α K ≠ 0 := fun h =>
    hK ((sumAlgEquiv ℤ β α).injective (h.trans (map_zero _).symm))
  obtain ⟨b, hb'⟩ := ne_zero_iff.1 hQ
  have hcoeff := sumAlgEquivEqCoeff K b
  have hmem : ∀ a ∈ ((sumAlgEquiv ℤ β α K).coeff b).support, Finsupp.sumElim b a ∈ K.support :=
    fun a ha => mem_support_iff.2 (hcoeff a ▸ mem_support_iff.1 ha)
  refine ⟨_, hb', ⟨Finset.sup_le fun a ha => ?_, ?_⟩, ?_⟩
  · exact ((Nat.le_add_left _ _).trans_eq (finsuppEqDegree_2 b a).symm).trans
      ((le_totalDegree (hmem a ha)).trans hb.1)
  · have hinj : Function.Injective (Finsupp.sumElim (γ := ℕ) b (β := α)) := fun a a' h => by
      simpa using congrArg (fun m => Finsupp.comapDomain Sum.inr m Sum.inr_injective.injOn) h
    refine le_trans ?_ hb.2
    calc ∑ a ∈ ((sumAlgEquiv ℤ β α K).coeff b).support,
          (((sumAlgEquiv ℤ β α K).coeff b).coeff a).natAbs
        = ∑ m ∈ ((sumAlgEquiv ℤ β α K).coeff b).support.image (Finsupp.sumElim b),
            (K.coeff m).natAbs := by
          rw [Finset.sum_image fun a _ a' _ h => hinj h]
          simp only [hcoeff]
      _ ≤ ∑ m ∈ K.support, (K.coeff m).natAbs :=
          Finset.sum_le_sum_of_subset (Finset.image_subset_iff.2 hmem)
  · have := congrArg (fun p : MvPolynomial β F => p.coeff b) h0
    simpa [aevalIdentity_386, coeff_map] using this

private theorem aevalBound_10 (cut : CutOutInWeightImpl) {σ γ F : Type} [Fintype σ] [DecidableEq σ]
    [Field F] [CharZero F] (c : γ → F) (T : Finset σ) (R : σ → MvPolynomial (γ ⊕ σ) ℤ)
    (t : σ → F)
    (hT : AevalPderivCondition T (fun i => (aeval (Sum.elim (fun j => C (c j)) X) (R i) : MvPolynomial σ F)) t)
    (K : MvPolynomial (T ⊕ γ) ℤ) (hK : (aeval (Sum.elim X (C ∘ c)) K : MvPolynomial T F) ≠ 0)
    (hAevalGt_2 : aeval (Sum.elim (fun i : T => t i) c) K = 0) :
    ∃ (ℓ : List T) (j : T),
      ℓ.length ≤ (aeval (Sum.elim X (C ∘ c)) K : MvPolynomial T F).totalDegree ∧
      AevalPderivCondition (T.erase j) (fun i => (aeval (Sum.elim (fun j => C (c j)) X)
        (Function.update R j (rename (Sum.elim (Sum.inr ∘ Subtype.val) Sum.inl)
          (ℓ.foldr (fun i Q => pderiv (Sum.inl i) Q) K)) i) : MvPolynomial σ F)) t := by
  obtain ⟨ℓ, j, hℓ, he⟩ := cut σ F F T _ t (aeval (Sum.elim X (C ∘ c)) K) hT
    (by rwa [Algebra.algebraMap_self, map_id]) (by rwa [aevalIdentity_67])
  refine ⟨ℓ, j, hℓ, ?_⟩
  convert he using 2 with i
  rcases eq_or_ne i j with rfl | hi
  · rw [Function.update_self, Function.update_self, aevalEqRename_5, aevalEqFoldr]
  · rw [Function.update_of_ne hi, Function.update_of_ne hi]

private theorem disjSumGtRename_2 {γ E F : Type} [Fintype γ] [Fintype E] [Field F] {U : Finset γ}
    {H : γ → MvPolynomial γ ℤ} {c : γ → F} (d : E → F) (h : AevalPderivCondition U H c) :
    AevalPderivCondition (U.disjSum Finset.univ) (Sum.elim (fun j => rename Sum.inl (H j)) 0)
      (Sum.elim c d) := by
  refine ⟨?_, fun v hvImpl hlinImpl => ?_⟩
  · rintro (j | e) hj
    · rw [Finset.inl_mem_disjSum] at hj
      simpa [aeval_rename] using h.1 j hj
    · simp at hj
  · have hw : (fun l => v (Sum.inl l)) = 0 := h.2 _ (fun l hl => hvImpl _ (by simpa using hl))
      fun j hj => by
        have := hlinImpl (Sum.inl j) (by simpa using hj)
        rw [Fintype.sum_sum_type] at this
        simpa [pderiv_rename Sum.inl_injective, aeval_rename,
          hvImpl (Sum.inr _) (by simp)] using this
    funext l
    rcases l with l | e
    · exact congrFun hw l
    · exact hvImpl _ (by simp)

private def finsuppEquivFunOnFinite_17 {τ : Type} [Finite τ] {g : ℕ} (e : τ → Fin (g + 1)) : τ →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm fun i => (e i : ℕ)

private def mvPolynomialInProof_354 (γ τ : Type) [Fintype τ] [DecidableEq τ] (g : ℕ) :
    MvPolynomial (τ ⊕ (γ ⊕ (τ → Fin (g + 1)))) ℤ :=
  ∑ e, rename Sum.inl (monomial (finsuppEquivFunOnFinite_17 e) 1) * X (Sum.inr (Sum.inr e))

private theorem monomialEqP {τ F : Type} [Fintype τ] [DecidableEq τ] [Field F] {g : ℕ}
    (P : MvPolynomial τ F) (hP : P.totalDegree ≤ g) :
    ∑ e : τ → Fin (g + 1), monomial (finsuppEquivFunOnFinite_17 e) (P.coeff (finsuppEquivFunOnFinite_17 e)) = P := by
  classical
  have hinj : Function.Injective (finsuppEquivFunOnFinite_17 (g := g) (τ := τ)) := fun e e' h =>
    funext fun i => Fin.ext (by simpa [finsuppEquivFunOnFinite_17] using DFunLike.congr_fun h i)
  rw [← Finset.sum_image (f := fun d => monomial d (P.coeff d)) fun e _ e' _ h => hinj h]
  conv_rhs => rw [P.as_sum]
  refine (Finset.sum_subset (fun d hd => ?_) fun d _ hd => ?_).symm
  · have hd' : ∀ i, d i < g + 1 := fun i =>
      Nat.lt_succ_of_le ((Finsupp.le_degree i d).trans ((le_totalDegree hd).trans hP))
    refine Finset.mem_image.2 ⟨fun i => ⟨d i, hd' i⟩, Finset.mem_univ _, ?_⟩
    ext i
    simp [finsuppEquivFunOnFinite_17]
  · simp [notMem_support_iff.1 hd]

private theorem aevalEqP_2 {γ τ F : Type} [Fintype τ] [DecidableEq τ] [Field F]
    {g : ℕ} (c : γ → F) (P : MvPolynomial τ F) (hP : P.totalDegree ≤ g) :
    (aeval (Sum.elim X (C ∘ Sum.elim c fun e => P.coeff (finsuppEquivFunOnFinite_17 e)))
      (mvPolynomialInProof_354 γ τ g) : MvPolynomial τ F) = P := by
  conv_rhs => rw [← monomialEqP P hP]
  simp only [mvPolynomialInProof_354, map_sum, map_mul, aeval_rename, aeval_X]
  refine Finset.sum_congr rfl fun e _ => ?_
  simp [monomial_eq, mul_comm]

private theorem boundedDegreeMvPolynomial_26 {γ τ : Type} [Fintype τ] [DecidableEq τ] {g : ℕ}
    (hτ : Fintype.card τ ≤ g) : Bounded ((g + 2) ^ (g + 2)) (mvPolynomialInProof_354 γ τ g) := by
  classical
  have hpowImpl : (g + 1) ^ Fintype.card τ ≤ (g + 2) ^ (g + 2) :=
    (Nat.pow_le_pow_right (by omega) hτ).trans
      ((Nat.pow_le_pow_left (by omega) g).trans (Nat.pow_le_pow_right (by omega) (by omega)))
  refine ⟨totalDegree_finsetSum_le fun e _ => ?_, ?_⟩
  · have hdegImpl : (finsuppEquivFunOnFinite_17 e).degree ≤ g * g := by
      rw [Finsupp.degree_eq_sum]
      calc ∑ i, finsuppEquivFunOnFinite_17 e i ≤ ∑ _i : τ, g :=
            Finset.sum_le_sum fun i _ => by simpa [finsuppEquivFunOnFinite_17] using Nat.lt_succ_iff.1 (e i).2
        _ = Fintype.card τ * g := by simp
        _ ≤ g * g := Nat.mul_le_mul_right _ hτ
    calc _ ≤ (finsuppEquivFunOnFinite_17 e).degree + 1 := by
          refine (totalDegree_mul _ _).trans ?_
          rw [totalDegree_X]
          exact Nat.add_le_add_right
            ((totalDegree_rename_le _ _).trans (totalDegree_monomial_le _ _)) 1
      _ ≤ (g + 2) ^ 2 := by nlinarith
      _ ≤ (g + 2) ^ (g + 2) := Nat.pow_le_pow_right (by omega) (by omega)
  · change supportCoeff_16 _ ≤ _
    calc _ ≤ ∑ _e : τ → Fin (g + 1), 1 := (supportCoeffBound_25 _ _).trans
          (Finset.sum_le_sum fun e _ => by
            rw [rename_monomial, X, monomial_mul_monomial, one_mul]
            exact supportCoeffLeNatAbs_7 _ _)
      _ = (g + 1) ^ Fintype.card τ := by simp
      _ ≤ 2 ^ (g + 2) ^ (g + 2) := hpowImpl.trans Nat.lt_two_pow_self.le

private theorem relativeInequalityAtEqCard_2 (cut : CutOutInWeightImpl) {σ F : Type} [Fintype σ] [Field F]
    [CharZero F] {g N : ℕ} (hN : 2 ^ g * g ≤ N) (S : MvPolynomialSmallAevalIsLeftData σ) (c : S.γ → F) (t : σ → F)
    (hS : S.CardNatAbsCondition g) (isIntegralInProof_181 : S.RelativeInequalityAt c t) (hex : Exceptional g (S.vEqAlgebraicIndependent c t)) :
    ∃ (S' : MvPolynomialSmallAevalIsLeftData σ) (c' : S'.γ → F), S'.CardNatAbsCondition N ∧ S'.RelativeInequalityAt c' t ∧ (∀ j', ∃ j, c' j' = c j) ∧
      (S'.T.card < S.T.card ∨ S'.T = S.T ∧ S'.U.card < S.U.card) := by
  classical
  obtain ⟨H, hH0, boundedDegree_138, cardFinset⟩ := hex
  have hCoeffLeN : g ≤ N := (Nat.le_mul_of_pos_left g (Nat.two_pow_pos g)).trans hN
  have hlen : ∀ k ≤ g, 2 ^ k * g ≤ N := fun k hk =>
    (Nat.mul_le_mul_right g (Nat.pow_le_pow_right two_pos hk)).trans hN
  have hK0 : rename Sum.swap H ≠ 0 := fun h =>
    hH0 (rename_injective _ Sum.swap_leftInverse.injective (h.trans (map_zero _).symm))
  have aevalPderiv_5 : Bounded g (rename Sum.swap H) := boundedDegreeRename _ boundedDegree_138
  by_cases hc : (aeval (Sum.elim X (C ∘ fun j : S.U => c j)) (rename Sum.swap H) :
      MvPolynomial S.T F) = 0
  · obtain ⟨h, listHeightLog, coneInProof_47, botInProof_2⟩ := hNeBoundedDegree_2 _ _ hK0 aevalPderiv_5 hc
    obtain ⟨ℓ, j, hℓ, he⟩ := cut S.γ ℤ F S.U S.H c h isIntegralInProof_181.1
      (fun h' => listHeightLog (map_injective _ (algebraMap ℤ F).injective_int (h'.trans (map_zero _).symm)))
      botInProof_2
    refine ⟨
      { γ := S.γ
        U := S.U.erase j
        H := Function.update S.H j (rename Subtype.val (ℓ.foldr (fun i P => pderiv i P) h))
        T := S.T
        R := S.R }, c, ⟨hS.1.trans hCoeffLeN, fun i => ?_, fun i => boundedDegree hCoeffLeN (hS.2.2 i)⟩,
      ⟨he, isIntegralInProof_181.2⟩, fun j' => ⟨j', rfl⟩, Or.inr ⟨rfl, Finset.card_erase_lt_of_mem j.2⟩⟩
    dsimp only
    rcases eq_or_ne i j with rfl | hi
    · rw [Function.update_self]
      exact boundedDegreeRename _
        (boundedDegree (hlen _ (hℓ.trans coneInProof_47.1)) (foldrLeBoundedDegree coneInProof_47 id ℓ))
    · rw [Function.update_of_ne hi]
      exact boundedDegree hCoeffLeN (hS.2.1 i)
  · have hKc : (aeval (Sum.elim X (C ∘ c)) (rename (Sum.map id Subtype.val) (rename Sum.swap H)) :
        MvPolynomial S.T F) = aeval (Sum.elim X (C ∘ fun j : S.U => c j)) (rename Sum.swap H) := by
      rw [aeval_rename]
      congr 2
      funext x
      rcases x with x | x <;> rfl
    have hAevalGt_2 : aeval (Sum.elim (fun i : S.T => t i) c)
        (rename (Sum.map id Subtype.val) (rename Sum.swap H)) = 0 := by
      rw [aeval_rename, aeval_rename]
      convert cardFinset using 3
      funext x
      rcases x with x | x <;> rfl
    obtain ⟨ℓ, j, hℓ, he⟩ := aevalBound_10 cut c S.T S.R t isIntegralInProof_181.2 _ (hKc ▸ hc) hAevalGt_2
    refine ⟨
      { γ := S.γ
        U := S.U
        H := S.H
        T := S.T.erase j
        R := Function.update S.R j (rename (Sum.elim (Sum.inr ∘ Subtype.val) Sum.inl)
          (ℓ.foldr (fun i Q => pderiv (Sum.inl i) Q)
            (rename (Sum.map id Subtype.val) (rename Sum.swap H)))) }, c,
      ⟨hS.1.trans hCoeffLeN, fun i => boundedDegree hCoeffLeN (hS.2.1 i), fun i => ?_⟩, ⟨isIntegralInProof_181.1, he⟩,
      fun j' => ⟨j', rfl⟩, Or.inl (Finset.card_erase_lt_of_mem j.2)⟩
    dsimp only
    rcases eq_or_ne i j with rfl | hi
    · rw [Function.update_self]
      have hdegImpl : ℓ.length ≤ g := hℓ.trans ((aevalLeTotalDegree_19 c _).trans
        ((totalDegree_rename_le _ _).trans aevalPderiv_5.1))
      exact boundedDegreeRename _ (boundedDegree (hlen _ hdegImpl)
        (foldrLeBoundedDegree (boundedDegreeRename _ aevalPderiv_5) Sum.inl ℓ))
    · rw [Function.update_of_ne hi]
      exact boundedDegree hCoeffLeN (hS.2.2 i)

private theorem relativeInequalityAtLtCard_3 (cut : CutOutInWeightImpl) {σ F : Type} [Fintype σ] [Field F]
    [NumberField F] {g N : ℕ} (hσ : Fintype.card σ ≤ g) (hN : 2 ^ g * (g + 2) ^ (g + 2) ≤ N)
    (S : MvPolynomialSmallAevalIsLeftData σ) (c : S.γ → F) (t : σ → F) (hS : S.CardNatAbsCondition g) (isIntegralInProof_181 : S.RelativeInequalityAt c t) (r : ℝ)
    (hrel : MvPolynomialAevalCondition_2 g r fun i : S.T => t i) :
    ∃ (S' : MvPolynomialSmallAevalIsLeftData σ) (c' : S'.γ → F), S'.CardNatAbsCondition N ∧ S'.RelativeInequalityAt c' t ∧
      (∀ j', (∃ j, c' j' = c j) ∨ ht (c' j') ≤ r) ∧ S'.T.card < S.T.card := by
  classical
  obtain ⟨P, hP0, hPdeg, hCoeffEqBy_9, hPz⟩ := hrel
  have hT : Fintype.card S.T ≤ g := (Fintype.card_coe S.T ▸ S.T.card_le_univ).trans hσ
  have hpowImpl : (g + 2) ^ (g + 2) ≤ N := (Nat.le_mul_of_pos_left _ (Nat.two_pow_pos g)).trans hN
  have hCoeffLeN : g ≤ N := ((Nat.le_self_pow (by omega) (g + 2)).trans' (by omega)).trans hpowImpl
  have hQ := aevalEqP_2 (γ := S.γ) c P hPdeg
  have hR : (fun i => (aeval (Sum.elim (fun j => C (Sum.elim c
      (fun e : S.T → Fin (g + 1) => P.coeff (finsuppEquivFunOnFinite_17 e)) j)) X)
        (rename (Sum.map Sum.inl id) (S.R i)) : MvPolynomial σ F)) =
      fun i => aeval (Sum.elim (fun j => C (c j)) X) (S.R i) := funext fun i => by
    rw [aeval_rename]
    congr 2
    funext x
    rcases x with x | x <;> rfl
  obtain ⟨ℓ, j, hℓ, he⟩ := aevalBound_10 cut _ S.T
    (fun i => rename (Sum.map Sum.inl id) (S.R i)) t (by rw [hR]; exact isIntegralInProof_181.2)
    (mvPolynomialInProof_354 S.γ S.T g) (by rw [hQ]; exact hP0)
    (by rw [← aevalIdentity_67, hQ]; exact hPz)
  rw [hQ] at hℓ
  refine ⟨
    { γ := S.γ ⊕ (S.T → Fin (g + 1))
      U := S.U.disjSum Finset.univ
      H := Sum.elim (fun j => rename Sum.inl (S.H j)) 0
      T := S.T.erase j
      R := Function.update (fun i => rename (Sum.map Sum.inl id) (S.R i)) j
        (rename (Sum.elim (Sum.inr ∘ Subtype.val) Sum.inl)
          (ℓ.foldr (fun i Q => pderiv (Sum.inl i) Q) (mvPolynomialInProof_354 S.γ S.T g))) },
    Sum.elim c fun e => P.coeff (finsuppEquivFunOnFinite_17 e), ⟨?_, ?_, fun i => ?_⟩,
    ⟨disjSumGtRename_2 _ isIntegralInProof_181.1, he⟩, ?_, Finset.card_erase_lt_of_mem j.2⟩
  · change Fintype.card (S.γ ⊕ (S.T → Fin (g + 1))) ≤ N
    rw [Fintype.card_sum, Fintype.card_fun, Fintype.card_fin]
    have hA : g < (g + 2) ^ g := g.lt_two_pow_self.trans_le (Nat.pow_le_pow_left (by omega) g)
    have h₁ : (g + 1) ^ Fintype.card S.T ≤ (g + 2) ^ g :=
      (Nat.pow_le_pow_right (by omega) hT).trans (Nat.pow_le_pow_left (by omega) g)
    calc Fintype.card S.γ + (g + 1) ^ Fintype.card S.T ≤ (g + 2) ^ g * 4 := by
          have := hS.1
          omega
      _ ≤ (g + 2) ^ g * (g + 2) ^ 2 := Nat.mul_le_mul_left _ (by nlinarith)
      _ = (g + 2) ^ (g + 2) := (pow_add _ _ _).symm
      _ ≤ N := hpowImpl
  · rintro (j | e)
    · exact boundedDegree hCoeffLeN (boundedDegreeRename _ (hS.2.1 j))
    · exact ⟨by simp, by simp⟩
  · dsimp only
    rcases eq_or_ne i j with rfl | hi
    · rw [Function.update_self]
      exact boundedDegreeRename _ (boundedDegree
        ((Nat.mul_le_mul_right _ (Nat.pow_le_pow_right two_pos (hℓ.trans hPdeg))).trans hN)
        (foldrLeBoundedDegree (boundedDegreeMvPolynomial_26 hT) Sum.inl ℓ))
    · rw [Function.update_of_ne hi]
      exact boundedDegree hCoeffLeN (boundedDegreeRename _ (hS.2.2 i))
  · rintro (j | e)
    · exact Or.inl ⟨j, rfl⟩
    · exact Or.inr (hCoeffEqBy_9 _)

theorem cutLeSelfPow : CutOutInWeightCondition_3 := by
  intro cut G G' hG g σ F _ _ _ S c t hσ hS isIntegralInProof_181
  have hN := leAddRightLeSelfPowLe hG g
  have hg : g ≤ (g + 2) ^ (g + 2) := (Nat.le_self_pow (by omega) (g + 2)).trans' (by omega)
  exact ⟨relativeInequalityAtEqCard_2 cut ((Nat.mul_le_mul_left _ hg).trans hN) S c t hS isIntegralInProof_181,
    fun r hrel => relativeInequalityAtLtCard_3 cut hσ hN S c t hS isIntegralInProof_181 r hrel⟩

end Arithmetic.V.EffectiveForm.PrimeCharPCondition
