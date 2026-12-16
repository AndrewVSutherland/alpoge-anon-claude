module
public import P.EffectiveVojtaInequality.SizeCalculusRules.Count

@[expose] public section

noncomputable section
namespace Arithmetic.V.EffectiveForm.SizeCalculus.SumAlgEquivComapDomainInlSumElimTheory
open MvPolynomial

variable {σ α β : Type}

def supportCoeff_2 (P : MvPolynomial σ ℤ) : ℕ := ∑ m ∈ P.support, (P.coeff m).natAbs

theorem supportCoeffEqCoeff {P : MvPolynomial σ ℤ} {S : Finset (σ →₀ ℕ)}
    (h : P.support ⊆ S) : supportCoeff_2 P = ∑ m ∈ S, (P.coeff m).natAbs :=
  Finset.sum_subset h fun m _ hm => by simp [notMem_support_iff.mp hm]

theorem supportCoeffBound_6 (P Q : MvPolynomial σ ℤ) :
    supportCoeff_2 (P + Q) ≤ supportCoeff_2 P + supportCoeff_2 Q := by
  classical
  rw [supportCoeffEqCoeff support_add,
    supportCoeffEqCoeff (Finset.subset_union_left (s₂ := Q.support)),
    supportCoeffEqCoeff (Finset.subset_union_right (s₁ := P.support)),
    ← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun m _ => by simpa using Int.natAbs_add_le _ _

theorem supportCoeffLeNatAbs_2 (m : σ →₀ ℕ) (c : ℤ) : supportCoeff_2 (monomial m c) = c.natAbs := by
  classical
  rw [supportCoeffEqCoeff support_monomial_subset]
  simp

theorem supportCoeffBound_8 (P Q : MvPolynomial σ ℤ) :
    supportCoeff_2 (P * Q) ≤ supportCoeff_2 P * supportCoeff_2 Q := by
  have hsum : ∀ (s : Finset (σ →₀ ℕ)) (f : (σ →₀ ℕ) → MvPolynomial σ ℤ),
      supportCoeff_2 (∑ i ∈ s, f i) ≤ ∑ i ∈ s, supportCoeff_2 (f i) :=
    Finset.le_sum_of_subadditive _ (by simp [supportCoeff_2]) supportCoeffBound_6
  conv_lhs => rw [P.as_sum, Q.as_sum, Finset.sum_mul_sum]
  refine (hsum _ _).trans ?_
  rw [supportCoeff_2, supportCoeff_2, Finset.sum_mul_sum]
  refine Finset.sum_le_sum fun a _ => (hsum _ _).trans (Finset.sum_le_sum fun b _ => ?_)
  simp [supportCoeffLeNatAbs_2, Int.natAbs_mul]

theorem supportCoeffEqOne_3 : supportCoeff_2 (1 : MvPolynomial σ ℤ) = 1 := by
  simpa using supportCoeffLeNatAbs_2 (0 : σ →₀ ℕ) 1

theorem boundedDegree {g g' : ℕ} (h : g ≤ g') {P : MvPolynomial σ ℤ} (hP : Bounded g P) :
    Bounded g' P :=
  ⟨hP.1.trans h, hP.2.trans (Nat.pow_le_pow_right two_pos h)⟩

theorem boundedDegreeMvPolynomial_2 : Bounded 0 (1 : MvPolynomial σ ℤ) :=
  ⟨by simp, by simp⟩

theorem boundedDegree_3 {a b : ℕ} {P Q : MvPolynomial σ ℤ} (hP : Bounded a P) (hQ : Bounded b Q) :
    Bounded (a + b) (P * Q) :=
  ⟨(totalDegree_mul P Q).trans (add_le_add hP.1 hQ.1), (supportCoeffBound_8 P Q).trans <| by
    rw [pow_add]; exact Nat.mul_le_mul hP.2 hQ.2⟩

theorem boundedDegreeMembership_3 {ι : Type} (s : Finset ι) (f : ι → MvPolynomial σ ℤ) {e : ℕ}
    (h : ∀ i ∈ s, Bounded e (f i)) : Bounded (s.card * e) (∏ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using boundedDegreeMvPolynomial_2
  | insert i s hi ih =>
    rw [Finset.prod_insert hi, Finset.card_insert_of_notMem hi, add_mul, one_mul, add_comm]
    exact boundedDegree_3 (h i (Finset.mem_insert_self i s))
      (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

theorem sumAlgEquivEqCoeff (R : MvPolynomial (α ⊕ β) ℤ) (m : α →₀ ℕ) (n : β →₀ ℕ) :
    ((sumAlgEquiv ℤ α β R).coeff m).coeff n = R.coeff (Finsupp.sumElim m n) := by
  classical
  induction R using MvPolynomial.induction_on' with
  | monomial k r =>
    obtain ⟨⟨k₁, k₂⟩, rfl⟩ := Finsupp.sumFinsuppAddEquivProdFinsupp.symm.surjective k
    simp only [sumAlgEquiv, monomial, AlgEquiv.trans_apply,
      Finsupp.sumFinsuppAddEquivProdFinsupp_symm_apply, AddMonoidAlgebra.lsingle_apply,
      AddMonoidAlgebra.domCongr_single, Finsupp.sumFinsuppAddEquivProdFinsupp_apply,
      Finsupp.comapDomain_inl_sumElim, Finsupp.comapDomain_inr_sumElim,
      AddMonoidAlgebra.curryAlgEquiv_single, AddMonoidAlgebra.coeff_single, Finsupp.single_apply]
    by_cases h₁ : k₁ = m
    · subst h₁
      by_cases h₂ : k₂ = n
      · simp [h₂]
      · have h : Finsupp.sumElim k₁ k₂ ≠ Finsupp.sumElim k₁ n := fun h => h₂ <| by
          ext i; simpa using DFunLike.congr_fun h (Sum.inr i)
        simp [h, h₂]
    · have h : Finsupp.sumElim k₁ k₂ ≠ Finsupp.sumElim m n := fun h => h₁ <| by
        ext i; simpa using DFunLike.congr_fun h (Sum.inl i)
      simp [h, h₁]
  | add p q hp hq => simp [hp, hq]

theorem finsuppEqSum_11 (m : α →₀ ℕ) (n : β →₀ ℕ) :
    ((Finsupp.sumElim m n).sum fun _ e => e) = (m.sum fun _ e => e) + n.sum fun _ e => e := by
  rw [Finsupp.sumElim_eq_add, Finsupp.sum_add_index' (fun _ => rfl) fun _ _ _ => rfl,
    Finsupp.sum_mapDomain_index (fun _ => rfl) fun _ _ _ => rfl,
    Finsupp.sum_mapDomain_index (fun _ => rfl) fun _ _ _ => rfl]

theorem boundedDegreeSumAlgEquiv {g : ℕ} {R : MvPolynomial (α ⊕ β) ℤ} (hR : Bounded g R)
    (m : α →₀ ℕ) : Bounded g ((sumAlgEquiv ℤ α β R).coeff m) := by
  classical
  set p := (sumAlgEquiv ℤ α β R).coeff m
  have hmem : ∀ n ∈ p.support, Finsupp.sumElim m n ∈ R.support := fun n hn => by
    rw [mem_support_iff, ← sumAlgEquivEqCoeff]; exact mem_support_iff.mp hn
  refine ⟨Finset.sup_le fun n hn => ?_, ?_⟩
  · refine le_trans ?_ ((le_totalDegree (hmem n hn)).trans hR.1)
    rw [finsuppEqSum_11]; exact Nat.le_add_left _ _
  · refine le_trans ?_ hR.2
    have hinj : Set.InjOn (Finsupp.sumElim m) (p.support : Set (β →₀ ℕ)) := fun a _ b _ h => by
      ext i; simpa using DFunLike.congr_fun h (Sum.inr i)
    calc supportCoeff_2 p = ∑ n ∈ p.support.image (Finsupp.sumElim m), (R.coeff n).natAbs := by
          rw [Finset.sum_image hinj]; simp [supportCoeff_2, p]
      _ ≤ supportCoeff_2 R := Finset.sum_le_sum_of_subset (by
          intro k hk; obtain ⟨n, hn, rfl⟩ := Finset.mem_image.mp hk; exact hmem n hn)

theorem aevalIdentity_95 {L K : Type} [CommRing L] [CommRing K] [Algebra L K] (u : α → K)
    (v : β → L) (R : MvPolynomial (α ⊕ β) ℤ) :
    aeval u (map (aeval (R := ℤ) v : MvPolynomial β ℤ →+* L) (sumAlgEquiv ℤ α β R)) =
      aeval (Sum.elim u (algebraMap L K ∘ v)) R := by
  induction R using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp [hp, hq]
  | mul_X p i hp => cases i <;> simp [hp]

end Arithmetic.V.EffectiveForm.SizeCalculus.SumAlgEquivComapDomainInlSumElimTheory
