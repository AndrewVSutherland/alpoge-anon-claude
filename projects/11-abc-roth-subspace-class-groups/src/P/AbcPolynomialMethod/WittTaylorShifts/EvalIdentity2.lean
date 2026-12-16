import P.AbcPolynomialMethod.WittTaylorShifts.MvPolynomial
import Q.WittVectorsAndTensors.WittAuxiliaryPolynomial.ArithmeticAction2
import P.AbcPolynomialMethod.WittTaylorShifts.CoordBlowupSubst

noncomputable section

namespace ExplicitBounds.PrimeCharPCondition_6

open MvPolynomial WittVectorDegrees

theorem wittVectorIdentity_13 (p : ℕ) [Fact p.Prime] {A B : Type} [CommRing A] [CommRing B] (g : A →+* B)
    {m : ℕ} (x₀ : A) (y : Fin m → A) :
    WittVector.map g (SharpInequalityReduction.wittVector_41 p x₀ y) = SharpInequalityReduction.wittVector_41 p (g x₀)
        (fun j => g (y j)) := by
  ext (_ | j)
  · simp [SharpInequalityReduction.wittVector_41]
  · simp only [WittVector.map_coeff, SharpInequalityReduction.wittVector_41, WittVector.coeff_mk]
    split_ifs <;> simp

variable (p : ℕ) [Fact p.Prime]

private def wittVector_70 {A : Type} [CommRing A] {s m : ℕ} (y : Fin s × Fin m → A) (n : ℕ)
    (i₀ i : Fin s) : WittVector p A :=
  SharpInequalityReduction.wittVector_41 p 1 (fun j => y (i₀, j)) ^ n *
    (if i = i₀ then 1 else SharpInequalityReduction.wittVector_41 p 1 fun j => y (i, j))

private theorem wittVectorIdentity_53 {A B : Type} [CommRing A] [CommRing B] (g : A →+* B) {s m : ℕ}
    (y : Fin s × Fin m → A) (n : ℕ) (i₀ i : Fin s) :
    WittVector.map g (wittVector_70 p y n i₀ i) = wittVector_70 p (fun v => g (y v)) n i₀ i := by
  unfold wittVector_70
  split_ifs <;> simp [wittVectorIdentity_13]

private def wittVectorToNat (R : Type) [CommRing R] {s : ℕ} (m : ℕ) (e : Fin s → ℤ) (i₀ : Fin s)
    (v : Fin s × Fin m) : SharpInequalityReduction.mvPolynomialInProof_51 R s m :=
  (wittVector_70 p (X : Fin s × Fin m → SharpInequalityReduction.mvPolynomialInProof_51 R s m) (e v.1 % (p : ℤ) ^ m).toNat
      i₀ v.1).coeff (v.2 + 1)

private theorem aevalIdentity_161 (R : Type) [CommRing R] {s : ℕ} (m : ℕ) (e : Fin s → ℤ)
    (i₀ : Fin s) :
    SharpInequalityReduction.coordBlowupSubst p R m e i₀ = aeval (wittVectorToNat p R m e i₀) :=
  rfl

omit [Fact p.Prime] in
private theorem mvPolynomialInProof_358 {R : Type} [CommRing R] {s m : ℕ} (i : Fin s) :
    CoeffCondition_3 (mvPolynomialInProof_308 (R := R) (SharpInequalityReduction.elimInProof_12 p (s := s) (m := m))) 0 m
      (SharpInequalityReduction.wittVector_41 p (A := SharpInequalityReduction.mvPolynomialInProof_51 R s m) 1
        fun j => X (i, j)) := by
  rintro (_ | j) _
  · simpa [SharpInequalityReduction.wittVector_41] using
      (mvPolynomialInProof_308 (R := R) (SharpInequalityReduction.elimInProof_12 p (s := s) (m := m))).one
  · simp only [SharpInequalityReduction.wittVector_41, WittVector.coeff_mk]
    split_ifs with h
    · refine monotoneMvPolynomial_4 _ (le_of_eq ?_)
        (mvPolynomialMembership_15 (R := R) (SharpInequalityReduction.elimInProof_12 p (s := s) (m := m)) (i, ⟨j, h⟩))
      simp only [SharpInequalityReduction.elimInProof_12]
      push_cast
      ring
    · exact zero_mem _

private theorem coeffMembership_8 {R : Type} [CommRing R] {s m : ℕ}
    [CharP (SharpInequalityReduction.mvPolynomialInProof_51 R s m) p] (n : ℕ) (i₀ : Fin s) (v : Fin s × Fin m) :
    (wittVector_70 p (X : Fin s × Fin m → SharpInequalityReduction.mvPolynomialInProof_51 R s m) n i₀ v.1).coeff (v.2 + 1) ∈
      addSubgroupMvPolynomial_2 (SharpInequalityReduction.elimInProof_12 p) (SharpInequalityReduction.elimInProof_12 p v : ℤ) := by
  have hm := monotoneMvPolynomial_4 (R := R) (SharpInequalityReduction.elimInProof_12 p (s := s) (m := m))
  have h1 : CoeffCondition_3 (mvPolynomialInProof_308 (R := R) (SharpInequalityReduction.elimInProof_12 p (s := s) (m := m))) 0 m
      (if v.1 = i₀ then 1 else SharpInequalityReduction.wittVector_41 p (A := SharpInequalityReduction.mvPolynomialInProof_51 R s m) 1
          fun j => X (v.1, j)) := by
    split_ifs
    · exact AnalyticAtCondition.toR hm AnalyticAtCondition.ackMembership
    · exact mvPolynomialInProof_358 p v.1
  have h : CoeffCondition_3 (mvPolynomialInProof_308 (R := R) (SharpInequalityReduction.elimInProof_12 p (s := s) (m := m))) 0 m
      (wittVector_70 p (X : Fin s × Fin m → SharpInequalityReduction.mvPolynomialInProof_51 R s m) n i₀ v.1) := by
    rw [wittVector_70]
    simpa only [add_zero] using CoeffCondition_3.mul hm (CoeffCondition_3.pow hm (mvPolynomialInProof_358 p i₀) n) h1
  refine hm (le_of_eq ?_) (h ((v.2 : ℕ) + 1) (by omega))
  simp only [SharpInequalityReduction.elimInProof_12]
  push_cast
  ring

theorem evalIdentity_108 (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p]
    (s m : ℕ) (R : Type) [CommRing R] [Algebra K R] (e : Fin s → ℤ) (i₀ : Fin s)
    (Q : SharpInequalityReduction.mvPolynomialInProof_51 R s m) :
    (∀ N, PolynomialCondition (SharpInequalityReduction.elimInProof_12 p) N Q →
        PolynomialCondition (SharpInequalityReduction.elimInProof_12 p) N (SharpInequalityReduction.coordBlowupSubst p R m e i₀ Q)) ∧
      (∀ V : Submodule K R, (∀ b, Q.coeff b ∈ V) →
        ∀ b, (SharpInequalityReduction.coordBlowupSubst p R m e i₀ Q).coeff b ∈ V) ∧
      ∀ (A : Type) [CommRing A] (f : R →+* A) (v' : Fin s × Fin m → A),
        eval₂ f v' (SharpInequalityReduction.coordBlowupSubst p R m e i₀ Q) =
          eval₂ f (fun v => ((SharpInequalityReduction.wittVector_41 p 1 (fun j => v' (i₀, j)) ^
              (e v.1 % (p : ℤ) ^ m).toNat *
            (if v.1 = i₀ then 1 else SharpInequalityReduction.wittVector_41 p 1
                fun j => v' (v.1, j)) : WittVector p A)).coeff
              ((v.2 : ℕ) + 1)) Q := by
  classical
  refine ⟨fun N hQ => ?_, fun V hQ b => ?_, fun A _ f v' => ?_⟩
  · rcases subsingleton_or_nontrivial R with hR | hR
    · intro b hb
      exact absurd (Subsingleton.elim _ _) (mem_support_iff.mp hb)
    have : CharP (SharpInequalityReduction.mvPolynomialInProof_51 R s m) p :=
      charP_of_injective_algebraMap (algebraMap K (SharpInequalityReduction.mvPolynomialInProof_51 R s m)).injective p
    rw [← polynomialConditionIff] at hQ ⊢
    rw [aevalIdentity_161]
    exact aevalMembership_7 _ _ _ (fun v => coeffMembership_8 p _ i₀ v) hQ
  · have hφ (v : Fin s × Fin m) :
        wittVectorToNat p R m e i₀ v ∈ (MvPolynomial.map (σ := Fin s × Fin m) (algebraMap K R)).range :=
      ⟨wittVectorToNat p K m e i₀ v, by
        rw [wittVectorToNat, wittVectorToNat, ← WittVector.map_coeff, wittVectorIdentity_53]
        simp [map_X]⟩
    rw [aevalIdentity_161, Q.as_sum, map_sum, coeff_sum]
    refine Submodule.sum_mem _ fun c _ => ?_
    rw [aeval_monomial, algebraMap_eq, coeff_C_mul]
    obtain ⟨P, hP⟩ := prod_mem (fun v _ => pow_mem (hφ v) _ :
      ∀ v ∈ c.support, wittVectorToNat p R m e i₀ v ^ c v ∈ _)
    rw [Finsupp.prod, ← hP, coeff_map, mul_comm, ← Algebra.smul_def]
    exact V.smul_mem _ (hQ c)
  · have hk : (eval₂Hom f v').comp (algebraMap R (SharpInequalityReduction.mvPolynomialInProof_51 R s m)) = f :=
      RingHom.ext fun r => by simp
    change eval₂Hom f v' (SharpInequalityReduction.coordBlowupSubst p R m e i₀ Q) = _
    rw [aevalIdentity_161, aeval_def, eval₂_comp_left, hk]
    congr 1
    funext v
    rw [Function.comp_apply, wittVectorToNat, ← WittVector.map_coeff, wittVectorIdentity_53]
    simp [wittVector_70]

end ExplicitBounds.PrimeCharPCondition_6
