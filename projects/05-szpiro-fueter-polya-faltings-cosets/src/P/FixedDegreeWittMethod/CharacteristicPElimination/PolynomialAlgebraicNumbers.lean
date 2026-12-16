module
public import P.FixedDegreeWittMethod.CharacteristicPElimination.ClsPadicValRat

@[expose] public section

open scoped BigOperators
noncomputable section
namespace Arithmetic.WittVectorMethod.IntegerPointTransfer
open ArithmeticProofFramework.PrimePowerModules.WittCoordinatePolynomials MvPolynomial Arithmetic.WittVectorMethod.Core Arithmetic.WittVectorMethod.RationalPointInProof

section
variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] [CharP K p] {n : ℕ} {ι : Type}

theorem qMemDep_6 {γ γ' : ℝ} (h : γ ≤ γ') :
    submoduleDep p (fun _ : ι => n) K 1 γ ≤ submoduleDep p (fun _ : ι => n) K 1 γ' :=
  fun _ hQ => depIffSupport.2 fun a ha => (depIffSupport.1 hQ a ha).trans h

private theorem depBound_8 (γ γ' : ℝ) :
    submoduleDep p (fun _ : ι => n) K 1 γ * submoduleDep p (fun _ : ι => n) K 1 γ' ≤ submoduleDep p (fun _ : ι => n) K 1 (γ + γ') :=
  Submodule.mul_le.2 fun _ hx _ hy => mulMemDep hx hy

theorem submoduleMapMonoLe_5 {κ : Type} {t t' : ℝ} (h : t ≤ t') (k : ℕ) (r : Pt p κ (MatrixCoeffCarrier K n ι)) :
    maximalIdealIdentity p K n t' k r ≤ maximalIdealIdentity p K n t k r :=
  Submodule.map_mono (inf_le_inf_right _ fun _ hQ => depIffSupport_3.2 fun a ha => h.trans (depIffSupport_3.1 hQ a ha))

theorem coeffIdentity_4 {S : Type} [CommRing S] (x : WittVector p S) (e : ℕ) : (x ^ e).coeff 0 = x.coeff 0 ^ e := by
  induction e with
  | zero => rw [pow_zero, pow_zero, WittVector.one_coeff_zero]
  | succ e ih => rw [pow_succ, WittVector.mul_coeff_zero, ih, pow_succ]

theorem renameIdentity_2 {σ τ S : Type} [CommRing S] [Algebra K S] (f : σ → τ) (x : τ → WittVector p S)
    (P : MvPolynomial σ (WittVector p K)) : mvPolynomialWittVector p K x (rename f P) = mvPolynomialWittVector p K (x ∘ f) P := by
  simp only [mvPolynomialWittVector, coe_eval₂Hom, eval₂_rename]

theorem coeEvalEvalEq {σ S : Type} [CommRing S] [Algebra K S] (x : σ → WittVector p S) (l : σ) :
    mvPolynomialWittVector p K x (X l) = x l := by
  simp only [mvPolynomialWittVector, coe_eval₂Hom, eval₂_X]
end

section
variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] [CharP K p] {α β : Type}

def polynomialAlgebraicNumbers_2 (den : MvPolynomial α (WittVector p K)) (num : β → MvPolynomial α (WittVector p K)) (l : β) :
    MvPolynomial (α ⊕ β) (WittVector p K) :=
  rename Sum.inl den * X (Sum.inr l) - rename Sum.inl (num l)

theorem relEqAevalIdentity (n : ℕ) (den : MvPolynomial α (WittVector p K)) (num : β → MvPolynomial α (WittVector p K)) :
    rel p K n den num = fun l => mvPolynomialWittVector p K (aevalIdentity p _ K) (polynomialAlgebraicNumbers_2 den num l) := by
  funext l
  simp only [polynomialAlgebraicNumbers_2, map_sub, map_mul, renameIdentity_2, coeEvalEvalEq]
  rfl

theorem denLeAdd {c : ℕ} {den : MvPolynomial α (WittVector p K)} {num : β → MvPolynomial α (WittVector p K)}
    (hden : den.totalDegree ≤ c) (hnum : ∀ l, (num l).totalDegree ≤ c) (l : β) :
    (polynomialAlgebraicNumbers_2 den num l).totalDegree ≤ c + 1 := by
  refine (totalDegree_sub _ _).trans (max_le ?_ ?_)
  · refine (totalDegree_mul _ _).trans ?_
    rw [totalDegree_X]
    exact Nat.add_le_add_right ((totalDegree_rename_le _ _).trans hden) 1
  · exact (totalDegree_rename_le _ _).trans ((hnum l).trans (Nat.le_succ c))
end

theorem equivEqZero : Arithmetic.WittVectorMethod.IntegerPointTransfer.PrimeCharPCondition_35 := by
  intro hT p _ K _ _ n α β _ _ den num c e θ b A C Y I hn hden hnum hC hH hI
  classical
  obtain ⟨-, hTT, hAlgebraMapIdentity_8, -, -⟩ := hT p K n
  set M := Submodule.span K {x | ∃ I', asIdealEqP p 1 I' ≤ θ ∧ x = D p K I' Y} ⊔
    submoduleInProof_15 p K n b (rel p K n den num)
  have mvPolynomialInProof_1019 : maximalIdealIdentity p K n 1 b (rel p K n den num) = submoduleInProof_15 p K n b (rel p K n den num) := rfl
  have key : ∀ J : ProjectiveVarietiesCondition fun _ : α ⊕ β => n, asIdealEqP p 1 J ≤ θ →
      D p K J (aevalIdentityInl p K n den ^ e * A) ∈ M * submoduleDep p _ K 1 ((c + 2) * b : ℕ) := by
    intro J hJImpl
    have h1 : D p K J (aevalIdentityInl p K n den ^ e * A - C * Y) ∈ M * submoduleDep p _ K 1 ((c + 2) * b : ℕ) := by
      rw [relEqAevalIdentity] at hH
      have := hTT (polynomialAlgebraicNumbers_2 den num) (c + 1) b ((θ + 1 : ℕ) : ℝ) (b : ℝ) J _
        (denLeAdd hden hnum) hH
      rw [← relEqAevalIdentity] at this
      refine mul_le_mul' ?_ (qMemDep_6 ?_) this
      · refine (submoduleMapMonoLe_5 ?_ b _).trans (mvPolynomialInProof_1019.le.trans le_sup_right)
        push_cast
        linarith
      · push_cast
        linarith
    have h2 : D p K J (C * Y) ∈ M * submoduleDep p _ K 1 ((c + 2) * b : ℕ) := by
      rw [mulEqHasAntidiagonal]
      refine Submodule.sum_mem _ fun q hq => ?_
      rw [Finset.HasAntidiagonal.mem_antidiagonal] at hq
      have hdegImpl := mLeAdd (p := p) (1 : α ⊕ β → ℝ) q.1 q.2
      rw [hq] at hdegImpl
      have h0 := degreeNonneg (p := p) (ω := (1 : α ⊕ β → ℝ)) (fun _ => zero_le_one) q.1
      have h0Impl := degreeNonneg (p := p) (ω := (1 : α ⊕ β → ℝ)) (fun _ => zero_le_one) q.2
      rw [mul_comm (D p K q.1 C)]
      refine Submodule.mul_mem_mul (Submodule.mem_sup_left (Submodule.subset_span
        (show D p K q.2 Y ∈ {x | ∃ I', asIdealEqP p 1 I' ≤ θ ∧ x = D p K I' Y} from ⟨q.2, ?_, rfl⟩)))
        (qMemDep_6 ?_ (depMembership q.1 hC))
      · linarith
      · have : (0 : ℝ) ≤ (c : ℝ) * b := by positivity
        push_cast
        nlinarith
    have := add_mem h1 h2
    rwa [map_sub, sub_add_cancel] at this
  have hRenameIdentity : (rename Sum.inl (den ^ e) : MvPolynomial (α ⊕ β) (WittVector p K)).totalDegree ≤ c * e :=
    (totalDegree_rename_le _ _).trans ((totalDegree_pow _ _).trans (by
      rw [Nat.mul_comm]; exact Nat.mul_le_mul_right e hden))
  have hAevalIdentityGt : (mvPolynomialWittVector p K (aevalIdentity p (fun _ : α ⊕ β => n) K)
      (rename Sum.inl (den ^ e) : MvPolynomial (α ⊕ β) (WittVector p K))).coeff 0 ^ p ^ (n - 1) =
      aevalIdentityInl p K n (β := β) den ^ e := by
    rw [renameIdentity_2, map_pow, coeffIdentity_4, aevalIdentityInl, ← pow_mul, ← pow_mul, Nat.mul_comm]
    rfl
  have hB := (hAlgebraMapIdentity_8 (rename Sum.inl (den ^ e)) (c * e) (θ + 1) A I hn hRenameIdentity (by push_cast; linarith)).1
  rw [hAevalIdentityGt, ← pow_mul] at hB
  have hspanImpl : Submodule.span K {x | ∃ I', asIdealEqP p 1 I' ≤ asIdealEqP p 1 I ∧ x = D p K I' (aevalIdentityInl p K n den ^ e * A)} ≤
      M * submoduleDep p _ K 1 ((c + 2) * b : ℕ) :=
    Submodule.span_le.2 fun _ ⟨I', hI', hx⟩ => hx ▸ key I' (hI'.trans hI)
  refine ((mul_le_mul' hspanImpl le_rfl).trans ?_) hB
  rw [mul_assoc]
  refine mul_le_mul' le_rfl ((depBound_8 _ _).trans (qMemDep_6 (le_of_eq ?_)))
  push_cast
  ring

end Arithmetic.WittVectorMethod.IntegerPointTransfer
