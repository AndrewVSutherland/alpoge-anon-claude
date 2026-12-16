import P.NumberFieldAbc.HasseDerivatives.IsPoint

section

noncomputable section
namespace Arithmetic.V.WittTaylorExpansion.EvalAddOfSqEqZeroIdealsTheory
open ArithmeticProofFramework ArithmeticProofFramework.PrimePowerModules.WittCoordinatePolynomials MvPolynomial Arithmetic.V Arithmetic.V.FinitePlaceCoreTheory
open Arithmetic.WittVectorMethod.Core (ModelInProof rowInProof)
open Arithmetic.WittVectorMethod.RationalPointInProof (MatrixCoeffCarrier BallEtaleSizedIteratesData)

section zifyInProof
variable {p : ℕ} [Fact p.Prime]

def wittVector_33 {S : Type} [CommRing S] (Φ : WittVectorDegrees.MulCompatibleAddSubgroups S) (m : ℕ) : WittVectorDegrees.MulCompatibleAddSubgroups (WittVector p S) where
  F γ := { carrier := {a | WittVectorDegrees.AnalyticAtCondition Φ γ m a}
           zero_mem' := WittVectorDegrees.AnalyticAtCondition.aevalIff
           add_mem' := fun ha hb => WittVectorDegrees.AnalyticAtCondition.add ha hb
           neg_mem' := fun ha => WittVectorDegrees.AnalyticAtCondition.existsCharZeroIsAlgClosed ha }
  one := WittVectorDegrees.AnalyticAtCondition.ackMembership
  mul := fun ha hb => WittVectorDegrees.AnalyticAtCondition.mul ha hb

theorem monotoneWittVector_2 {S : Type} [CommRing S] {Φ : WittVectorDegrees.MulCompatibleAddSubgroups S} (hΦ : Monotone Φ.F) (m : ℕ) :
    Monotone (wittVector_33 (p := p) Φ m).F := fun _ _ h _ ha => WittVectorDegrees.AnalyticAtCondition.mono hΦ ha h

end zifyInProof

def mvPolynomialInProof_29 {σ A : Type} [CommRing A] (𝔉 : WittVectorDegrees.MulCompatibleAddSubgroups A) (w : σ → ℕ) (k : ℤ) :
    WittVectorDegrees.MulCompatibleAddSubgroups (MvPolynomial σ A) where
  F x := { carrier := {P | ∀ a, P.coeff a ∈ 𝔉.F (x + k * Finsupp.weight w a)}
           zero_mem' := fun a => by simp
           add_mem' := fun hP hQ a => by simpa using add_mem (hP a) (hQ a)
           neg_mem' := fun hP a => by rw [coeff_neg]; exact neg_mem (hP a) }
  one := by
    intro a
    classical
    rw [coeff_one]
    split_ifs with h
    · subst h; simpa using 𝔉.one
    · exact zero_mem _
  mul := by
    intro x y P Q hP hQ a
    classical
    rw [coeff_mul]
    refine sum_mem fun b hb => ?_
    rw [Finset.HasAntidiagonal.mem_antidiagonal] at hb
    have := 𝔉.mul (hP b.1) (hQ b.2)
    convert this using 2
    rw [← hb, map_add]; push_cast; ring

theorem monotoneMvPolynomial_2 {σ A : Type} [CommRing A] {𝔉 : WittVectorDegrees.MulCompatibleAddSubgroups A} (monotoneInProof_94 : Monotone 𝔉.F) (w : σ → ℕ)
    (k : ℤ) :
    Monotone (mvPolynomialInProof_29 𝔉 w k).F := fun _ _ h _ hP a => monotoneInProof_94 (by linarith) (hP a)

def supportSup_3 {σ : Type} (a : Polynomial (MvPolynomial σ ℤ)) : ℕ :=
  a.support.sup fun k => (a.coeff k).totalDegree + k

section Eval
variable {γ ι B : Type} [CommRing B]

theorem derivationMemTotalDegree (𝔉 : WittVectorDegrees.MulCompatibleAddSubgroups B) (monotoneInProof_94 : Monotone 𝔉.F) {c : γ → B} {x : ι → B}
    (hc : ∀ g, c g ∈ 𝔉.F 1) (hx : ∀ i, x i ∈ 𝔉.F 1) (Q : MvPolynomial (γ ⊕ ι) ℤ) :
    derivationInProof_2 c x Q ∈ 𝔉.F Q.totalDegree := by
  rw [derivationInProof_2, coe_eval₂Hom, eval₂_eq]
  refine sum_mem fun a ha => ?_
  have hvImpl : ∀ v, Sum.elim c x v ∈ 𝔉.F 1 := fun v => by cases v <;> simp [hc, hx]
  have h1 : (∏ i ∈ a.support, Sum.elim c x i ^ a i) ∈ 𝔉.F (∑ i ∈ a.support, (a i : ℤ)) :=
    WittVectorDegrees.MulCompatibleAddSubgroups.inlMemInr 𝔉 fun i _ => by simpa using WittVectorDegrees.MulCompatibleAddSubgroups.pow 𝔉 (hvImpl i) (a i)
  have h2 := 𝔉.mul (WittVectorDegrees.MulCompatibleAddSubgroups.natAbsMvPolynomial 𝔉 (Q.coeff a)) h1
  refine monotoneInProof_94 ?_ (by simpa using h2)
  have := le_totalDegree ha
  rw [Finsupp.sum] at this
  exact_mod_cast this

theorem evalDerivationMemSupportSup (𝔉 : WittVectorDegrees.MulCompatibleAddSubgroups B) (monotoneInProof_94 : Monotone 𝔉.F) {c : γ → B} {x : ι → B} {Θ : B}
    (hc : ∀ g, c g ∈ 𝔉.F 1) (hx : ∀ i, x i ∈ 𝔉.F 1) (hΘ : Θ ∈ 𝔉.F 1)
    (a : Polynomial (MvPolynomial (γ ⊕ ι) ℤ)) :
    evalDerivation c x Θ a ∈ 𝔉.F (supportSup_3 a) := by
  rw [evalDerivation, Polynomial.eval₂_eq_sum, Polynomial.sum_def]
  refine sum_mem fun k hk => ?_
  have h := 𝔉.mul (derivationMemTotalDegree 𝔉 monotoneInProof_94 hc hx (a.coeff k)) (by simpa using WittVectorDegrees.MulCompatibleAddSubgroups.pow 𝔉 hΘ k)
  refine monotoneInProof_94 ?_ h
  have : (a.coeff k).totalDegree + k ≤ supportSup_3 a :=
    Finset.le_sup (f := fun k => (a.coeff k).totalDegree + k) hk
  exact_mod_cast this

variable {B' : Type} [CommRing B']

theorem wittVectorEqDerivation (g : B →+* B') (c : γ → B) (x : ι → B) (Q : MvPolynomial (γ ⊕ ι) ℤ) :
    g (derivationInProof_2 c x Q) = derivationInProof_2 (g ∘ c) (g ∘ x) Q := by
  show (g.comp (eval₂Hom (Int.castRingHom B) (Sum.elim c x))) Q = _
  rw [comp_eval₂Hom, RingHom.ext_int (g.comp (Int.castRingHom B)) (Int.castRingHom B')]
  have : (fun i => g (Sum.elim c x i)) = Sum.elim (g ∘ c) (g ∘ x) := funext fun i => by
    cases i <;> rfl
  rw [this]; rfl

theorem elimIdentity (g : B →+* B') (c : γ → B) (x : ι → B) (Θ : B)
    (a : Polynomial (MvPolynomial (γ ⊕ ι) ℤ)) :
    g (evalDerivation c x Θ a) = evalDerivation (g ∘ c) (g ∘ x) (g Θ) a := by
  rw [evalDerivation, Polynomial.hom_eval₂, evalDerivation]
  congr 1
  exact RingHom.ext fun Q => wittVectorEqDerivation g c x Q

theorem evalDerivationMemI (I : Ideal B) (c : γ → B) {x x' : ι → B} {Θ carrierInProof : B}
    (hx : ∀ i, x i - x' i ∈ I)
    (hΘ : Θ - carrierInProof ∈ I) (a : Polynomial (MvPolynomial (γ ⊕ ι) ℤ)) :
        evalDerivation c x Θ a - evalDerivation c x' carrierInProof a ∈ I := by
  have h1 : (Ideal.Quotient.mk I) ∘ x = (Ideal.Quotient.mk I) ∘ x' :=
    funext fun i => Ideal.Quotient.eq.2 (hx i)
  rw [← Ideal.Quotient.eq, elimIdentity, elimIdentity, h1, Ideal.Quotient.eq.2 hΘ]

end Eval

section Weights
variable {p : ℕ} [Fact p.Prime]

def depInProof_2 (p : ℕ) {ι : Type} {dep : ι → ℕ} (v : elimInr dep) : ℕ := p ^ v.1.2

theorem sumEqFinsupp {κ : Type} [Fintype κ] [DecidableEq κ] {n : ℕ} (J : ProjectiveVarietiesCondition fun _ : κ => n) :
    ∑ k, mapDomainEqDegree p J k = Finsupp.weight (depInProof_2 p) J := by
  induction J using Finsupp.induction_linear with
  | zero => simp [mapDomainEqDegree]
  | add a b ha hb => simp only [mapDomainEqDegree, map_add, Finset.sum_add_distrib] at ha hb ⊢; rw [ha, hb]
  | single v k => simp [mapDomainEqDegree, depInProof_2, Finsupp.weight_apply, Finsupp.sum_single_index]

theorem powEqFinsupp {ι : Type} [Fintype ι] [DecidableEq ι] {n : ℕ} (J : ProjectiveVarietiesCondition fun _ : ι => n) :
    asIdealEqP p 1 J * (p : ℝ) ^ n = (Finsupp.weight (depInProof_2 p) J : ℝ) * p := by
  have h := finsuppEqPow (p := p) (dep := fun _ : ι => n) (n := n) (fun _ => le_rfl) Finset.univ J
  have h1 : valuationLtOne_2 (Finset.univ : Finset ι) = 1 := funext fun l => by simp [valuationLtOne_2]
  have h2 : depInProof_3 p n (Finset.univ : Finset ι) = (depInProof_2 p : elimInr (fun _ : ι => n) → ℕ) :=
    funext fun v => by simp [depInProof_3, depInProof_2]
  rw [h1, h2] at h
  linarith

end Weights

section Ideals

def idealMvPolynomial_36 (ν κ A : Type) [CommRing A] [Fintype ν] : Ideal (MvPolynomial (ν ⊕ κ) A) where
  carrier := {P | ∀ a ∈ P.support, (∃ k, a (.inr k) ≠ 0) ∨ 2 ≤ ∑ l, a (.inl l)}
  zero_mem' := by simp
  add_mem' := fun {P Q} hP hQ a ha => by
    classical
    rcases Finset.mem_union.mp (support_add ha) with h | h
    exacts [hP a h, hQ a h]
  smul_mem' := fun c {P} hP a ha => by
    classical
    rw [smul_eq_mul] at ha
    obtain ⟨d, -, e, he, rfl⟩ := Finset.mem_add.mp (support_mul c P ha)
    rcases hP e he with ⟨k, hk⟩ | h
    · exact .inl ⟨k, by simp only [Finsupp.add_apply]; omega⟩
    · exact .inr (h.trans (Finset.sum_le_sum fun l _ => by simp))

variable {ν κ A : Type} [CommRing A] [Fintype ν]

theorem inrMembership_5 (k : κ) : (X (.inr k) : MvPolynomial (ν ⊕ κ) A) ∈ idealMvPolynomial_36 ν κ A := by
  intro a ha
  classical
  rw [mem_support_iff, coeff_X'] at ha
  split_ifs at ha with h
  · subst h; exact .inl ⟨k, by simp⟩
  · exact absurd rfl ha

theorem inlMembership_5 (u : ν) : (X (.inl u) : MvPolynomial (ν ⊕ κ) A) ^ 2 ∈ idealMvPolynomial_36 ν
    κ A := by
  intro a ha
  classical
  rw [X_pow_eq_monomial, mem_support_iff, coeff_monomial] at ha
  split_ifs at ha with h
  · subst h
    refine .inr ?_
    calc 2 = (Finsupp.single (Sum.inl u : ν ⊕ κ) 2) (.inl u) := by simp
      _ ≤ ∑ l, (Finsupp.single (Sum.inl u : ν ⊕ κ) 2) (.inl l) :=
        Finset.single_le_sum (f := fun l => (Finsupp.single (Sum.inl u : ν ⊕ κ) 2) (.inl l))
          (fun _ _ => Nat.zero_le _) (Finset.mem_univ u)
  · exact absurd rfl ha

theorem derivationMemI {γ ι B : Type} [CommRing B] (I : Ideal B) (c : γ → B) {x x' : ι → B}
    (hx : ∀ i, x i - x' i ∈ I) (Q : MvPolynomial (γ ⊕ ι) ℤ) : derivationInProof_2 c x Q - derivationInProof_2 c x' Q ∈ I := by
  have h1 : (Ideal.Quotient.mk I) ∘ x = (Ideal.Quotient.mk I) ∘ x' :=
    funext fun i => Ideal.Quotient.eq.2 (hx i)
  rw [← Ideal.Quotient.eq, wittVectorEqDerivation, wittVectorEqDerivation, h1]

theorem evalDerivationMembership {γ : Type} (u : ν) (c : γ → MvPolynomial (ν ⊕ κ) A) {ι : Type}
    (x : ι → MvPolynomial (ν ⊕ κ) A) (Θ : MvPolynomial (ν ⊕ κ) A)
    (a : Polynomial (MvPolynomial (γ ⊕ ι) ℤ)) :
    evalDerivation c x (Θ + X (.inl u)) a - evalDerivation c x Θ a - evalDerivation c x Θ
        (Polynomial.derivative a) * X (.inl u) ∈
      idealMvPolynomial_36 ν κ A := by
  rw [← Ideal.Quotient.eq_zero_iff_mem]
  have hy : (Ideal.Quotient.mk (idealMvPolynomial_36 ν κ A) (X (.inl u))) ^ 2 = 0 := by
    rw [← map_pow, Ideal.Quotient.eq_zero_iff_mem]; exact inlMembership_5 u
  rw [map_sub, map_sub, map_mul, elimIdentity, elimIdentity, elimIdentity, map_add]
  simp only [evalDerivation, ← Polynomial.eval_map]
  rw [Polynomial.eval_add_of_sq_eq_zero _ _ _ hy, Polynomial.derivative_map]
  ring

def idealInProof_14 {R : Type} [CommRing R] (𝔉 : WittVectorDegrees.MulCompatibleAddSubgroups R) (htop : ∀ a, a ∈ 𝔉.F 0) (x : ℤ) : Ideal R where
  carrier := 𝔉.F x
  zero_mem' := zero_mem _
  add_mem' := add_mem
  smul_mem' := fun c a ha => by simpa using 𝔉.mul (htop c) ha

end Ideals

section erwInProof_2
variable {σ A : Type} [CommRing A] {𝔉 : WittVectorDegrees.MulCompatibleAddSubgroups A}

theorem mvPolynomialIffCoeff (w : σ → ℕ) (k x : ℤ) (P : MvPolynomial σ A) :
    P ∈ (mvPolynomialInProof_29 𝔉 w k).F x ↔ ∀ a, P.coeff a ∈ 𝔉.F (x + k * Finsupp.weight w a) := Iff.rfl

theorem mvPolynomialMembership_4 (w : σ → ℕ) (k : ℤ) {z : A} {x : ℤ} (hz : z ∈ 𝔉.F x) :
    (C z : MvPolynomial σ A) ∈ (mvPolynomialInProof_29 𝔉 w k).F x := by
  rw [mvPolynomialIffCoeff]
  intro a
  classical
  rw [coeff_C]
  split_ifs with h
  · subst h; simpa using hz
  · exact zero_mem _

theorem mvPolynomialMembership_3 (monotoneInProof_94 : Monotone 𝔉.F) (w : σ → ℕ) {k : ℤ} (hk : 0 ≤ k) (v : σ) :
    (X v : MvPolynomial σ A) ∈ (mvPolynomialInProof_29 𝔉 w k).F 0 := by
  rw [mvPolynomialIffCoeff]
  intro a
  classical
  rw [coeff_X']
  split_ifs with h
  · exact monotoneInProof_94 (by rw [zero_add]; exact mul_nonneg hk (Nat.cast_nonneg _)) 𝔉.one
  · exact zero_mem _

end erwInProof_2

section EvalMvPolynomialCondition
variable {γ Φ B : Type} {s : ℕ} (𝓜 : ModelInProof γ s Φ B)

def maxSupportSup : ℕ :=
  max (1 + max (supportSup_3 𝓜.W) (supportSup_3 (Polynomial.derivative 𝓜.W))) (2 + 𝓜.dl.totalDegree)

def univSup_7 [Fintype Φ] : ℕ :=
  Finset.univ.sup (fun f => supportSup_3 (𝓜.el f)) + 2 + 2 * maxSupportSup 𝓜

variable {S : Type} [CommRing S]

def mvPolynomialInProof_144 (c : γ → S) (T : Fin s → S) (Θ matrixInProof_91 : S) : MvPolynomial (Unit ⊕ Fin s) S :=
  -C matrixInProof_91 * (evalDerivation (C ∘ c) (fun i => C (T i) + X (.inr i)) (C Θ + X (.inl ())) 𝓜.W -
    evalDerivation (C ∘ c) (C ∘ T) (C Θ) 𝓜.W - evalDerivation (C ∘ c) (C ∘ T) (C Θ)
        (Polynomial.derivative 𝓜.W) * X (.inl ()))

def mvPolynomialInProof_152 (c : γ → S) (T : Fin s → S) (vb : S) : MvPolynomial (Unit ⊕ Fin s) S :=
  -C vb * (derivationInProof_2 (C ∘ c) (fun i => C (T i) + X (.inr i)) 𝓜.dl - derivationInProof_2 (C ∘ c) (C ∘ T) 𝓜.dl) *
      (C vb + X (.inl ()))

def matrixZMod (c : γ → S) (T : Fin s → S) (Θ vb : S) (v : Φ → S) (ε : Fin s → S) (η η' : S) (f : Φ) : S :=
  v (𝓜.inv f) * (evalDerivation c (fun i => T i + ε i) (Θ + η) (𝓜.el f) * (vb + η') - evalDerivation c T Θ
      (𝓜.el f) * vb)

theorem mvPolynomialMembership_10 (c : γ → S) (T : Fin s → S) (Θ matrixInProof_91 : S) :
    mvPolynomialInProof_144 𝓜 c T Θ matrixInProof_91 ∈ idealMvPolynomial_36 Unit (Fin s) S := by
  have h1 := evalDerivationMemI (idealMvPolynomial_36 Unit (Fin s) S) (C ∘ c) (x := fun i => C (T i) + X (.inr i))
    (x' := C ∘ T) (Θ := C Θ + X (.inl ())) (carrierInProof := C Θ + X (.inl ()))
    (fun i => by simpa using inrMembership_5 (ν := Unit) (A := S) i) (by simp) 𝓜.W
  have h2 := evalDerivationMembership (κ := Fin s) () (C ∘ c) (C ∘ T) (C Θ) 𝓜.W
  have := Ideal.mul_mem_left _ (-C matrixInProof_91) (add_mem h1 h2)
  rw [mvPolynomialInProof_144]
  convert this using 2
  ring

theorem mvPolynomialMembership_8 (c : γ → S) (T : Fin s → S) (vb : S) :
    mvPolynomialInProof_152 𝓜 c T vb ∈ idealMvPolynomial_36 Unit (Fin s) S := by
  have h := derivationMemI (idealMvPolynomial_36 Unit (Fin s) S) (C ∘ c) (x := fun i => C (T i) + X (.inr i))
      (x' := C ∘ T)
    (fun i => by simpa using inrMembership_5 (ν := Unit) (A := S) i) 𝓜.dl
  exact Ideal.mul_mem_right _ _ (Ideal.mul_mem_left _ _ h)

section EtaleCoordinatesGenusCondition
variable (𝔉 : WittVectorDegrees.MulCompatibleAddSubgroups S) (monotoneInProof_94 : Monotone 𝔉.F) {c : γ → S} {T : Fin s → S}
  (hc : ∀ g, c g ∈ 𝔉.F 1) (hT : ∀ i, T i ∈ 𝔉.F 1)
include monotoneInProof_94 hc hT

theorem mvPolynomialMembership_11 {Θ matrixInProof_91 : S} (hΘ : Θ ∈ 𝔉.F 1) (hMatrixMembership : matrixInProof_91 ∈ 𝔉.F 1) :
    mvPolynomialInProof_144 𝓜 c T Θ matrixInProof_91 ∈ (mvPolynomialInProof_29 𝔉 (fun _ : Unit ⊕ Fin s => 0) 0).F (maxSupportSup 𝓜) := by
  set 𝔊 := mvPolynomialInProof_29 𝔉 (fun _ : Unit ⊕ Fin s => 0) 0
  have hm : Monotone 𝔊.F := monotoneMvPolynomial_2 monotoneInProof_94 _ _
  have hX : ∀ v, (X v : MvPolynomial (Unit ⊕ Fin s) S) ∈ 𝔊.F 1 :=
    fun v => hm zero_le_one (mvPolynomialMembership_3 monotoneInProof_94 _ le_rfl v)
  have hC : ∀ {z}, z ∈ 𝔉.F 1 → (C z : MvPolynomial (Unit ⊕ Fin s) S) ∈ 𝔊.F 1 :=
      fun h => mvPolynomialMembership_4 _ _ h
  have hc' : ∀ g, (C ∘ c) g ∈ 𝔊.F 1 := fun g => hC (hc g)
  have h1 := evalDerivationMemSupportSup 𝔊 hm hc' (fun i => add_mem (hC (hT i)) (hX (.inr i)))
      (add_mem (hC hΘ) (hX (.inl ()))) 𝓜.W
  have h2 := evalDerivationMemSupportSup 𝔊 hm hc' (fun i => hC (hT i)) (hC hΘ) 𝓜.W
  have h3 := 𝔊.mul (evalDerivationMemSupportSup 𝔊 hm hc' (fun i => hC (hT i)) (hC hΘ) (Polynomial.derivative 𝓜.W))
    (mvPolynomialMembership_3 monotoneInProof_94 _ le_rfl (.inl ()))
  have h4 := sub_mem (sub_mem (hm (le_max_left (supportSup_3 𝓜.W : ℤ)
      (supportSup_3 (Polynomial.derivative 𝓜.W))) h1)
    (hm (le_max_left (supportSup_3 𝓜.W : ℤ) (supportSup_3 (Polynomial.derivative 𝓜.W))) h2))
    (hm (by simp) h3)
  have h5 := 𝔊.mul (neg_mem (hC hMatrixMembership)) h4
  rw [mvPolynomialInProof_144]
  refine hm ?_ h5
  simp only [maxSupportSup]; push_cast; omega

theorem mvPolynomialMembership_9 {vb : S} (hvb : vb ∈ 𝔉.F 1) :
    mvPolynomialInProof_152 𝓜 c T vb ∈ (mvPolynomialInProof_29 𝔉 (fun _ : Unit ⊕ Fin s => 0) 0).F (maxSupportSup 𝓜) := by
  set 𝔊 := mvPolynomialInProof_29 𝔉 (fun _ : Unit ⊕ Fin s => 0) 0
  have hm : Monotone 𝔊.F := monotoneMvPolynomial_2 monotoneInProof_94 _ _
  have hX : ∀ v, (X v : MvPolynomial (Unit ⊕ Fin s) S) ∈ 𝔊.F 1 :=
    fun v => hm zero_le_one (mvPolynomialMembership_3 monotoneInProof_94 _ le_rfl v)
  have hC : ∀ {z}, z ∈ 𝔉.F 1 → (C z : MvPolynomial (Unit ⊕ Fin s) S) ∈ 𝔊.F 1 :=
      fun h => mvPolynomialMembership_4 _ _ h
  have hc' : ∀ g, (C ∘ c) g ∈ 𝔊.F 1 := fun g => hC (hc g)
  have h1 := derivationMemTotalDegree 𝔊 hm hc' (fun i => add_mem (hC (hT i)) (hX (.inr i))) 𝓜.dl
  have h2 := derivationMemTotalDegree 𝔊 hm hc' (fun i => hC (hT i)) 𝓜.dl
  have h5 := 𝔊.mul (𝔊.mul (neg_mem (hC hvb)) (sub_mem h1 h2)) (add_mem (hC hvb) (hX (.inl ())))
  rw [mvPolynomialInProof_152]
  refine hm ?_ h5
  simp only [maxSupportSup]; push_cast; omega

theorem matrixZModMemSupportSup {Θ vb : S} {v : Φ → S} {ε : Fin s → S} {η η' : S} (hΘ : Θ ∈ 𝔉.F 1)
    (hvb : vb ∈ 𝔉.F 1)
    (hvImpl : ∀ f, v f ∈ 𝔉.F 1) (hε : ∀ i, ε i ∈ 𝔉.F 0) (hη : η ∈ 𝔉.F 0) (existsCongr : η' ∈ 𝔉.F 0) (f : Φ) :
    matrixZMod 𝓜 c T Θ vb v ε η η' f ∈ 𝔉.F (1 + (supportSup_3 (𝓜.el f) + 1)) := by
  have h1 := evalDerivationMemSupportSup 𝔉 monotoneInProof_94 hc (fun i => add_mem (hT i) (monotoneInProof_94 zero_le_one (hε i)))
    (add_mem hΘ (monotoneInProof_94 zero_le_one hη)) (𝓜.el f)
  have h2 := 𝔉.mul h1 (add_mem hvb (monotoneInProof_94 zero_le_one existsCongr))
  have h3 := 𝔉.mul (evalDerivationMemSupportSup 𝔉 monotoneInProof_94 hc hT hΘ (𝓜.el f)) hvb
  exact 𝔉.mul (hvImpl _) (sub_mem h2 h3)

end EtaleCoordinatesGenusCondition

theorem matrixZModMemI (I : Ideal S) (c : γ → S) (T : Fin s → S) (Θ vb : S) (v : Φ → S)
    {ε : Fin s → S} {η η' : S}
    (hε : ∀ i, ε i ∈ I) (hη : η ∈ I) (existsCongr : η' ∈ I) (f : Φ) : matrixZMod 𝓜 c T Θ vb v ε η η' f ∈ I := by
  have hX := evalDerivationMemI I c (x := fun i => T i + ε i) (x' := T) (Θ := Θ + η) (carrierInProof := Θ)
    (fun i => by simpa using hε i) (by simpa using hη) (𝓜.el f)
  have : matrixZMod 𝓜 c T Θ vb v ε η η' f = v (𝓜.inv f) *
      ((evalDerivation c (fun i => T i + ε i) (Θ + η) (𝓜.el f) -
      evalDerivation c T Θ (𝓜.el f)) * (vb + η') + evalDerivation c T Θ (𝓜.el f) * η') := by rw [matrixZMod]; ring
  rw [this]
  exact I.mul_mem_left _ (add_mem (I.mul_mem_right _ hX) (I.mul_mem_left _ existsCongr))

variable {S' : Type} [CommRing S']

theorem matrixZModIdentity_7 (g : S →+* S') (c : γ → S) (T : Fin s → S) (Θ vb : S) (v : Φ → S) (ε : Fin s → S)
    (η η' : S)
    (f : Φ) : g (matrixZMod 𝓜 c T Θ vb v ε η η' f) =
      matrixZMod 𝓜 (g ∘ c) (g ∘ T) (g Θ) (g vb) (g ∘ v) (g ∘ ε) (g η) (g η') f := by
  simp only [matrixZMod, map_mul, map_sub, map_add, elimIdentity, Function.comp_def]

theorem evalEqMatrix_2 (g : S →+* S') (y : Unit ⊕ Fin s → S') (c : γ → S) (T : Fin s → S)
    (Θ matrixInProof_91 : S) :
    eval₂Hom g y (mvPolynomialInProof_144 𝓜 c T Θ matrixInProof_91) =
        -g matrixInProof_91 * (evalDerivation (g ∘ c) (fun i => g (T i) + y (.inr i))
      (g Θ + y (.inl ())) 𝓜.W - evalDerivation (g ∘ c) (g ∘ T) (g Θ) 𝓜.W -
      evalDerivation (g ∘ c) (g ∘ T) (g Θ) (Polynomial.derivative 𝓜.W) * y (.inl ())) := by
  simp only [mvPolynomialInProof_144, map_mul, map_neg, map_sub, map_add, elimIdentity, Function.comp_def,
      eval₂Hom_C,
    eval₂Hom_X']

theorem evalEqDerivation_2 (g : S →+* S') (y : Unit ⊕ Fin s → S') (c : γ → S) (T : Fin s → S)
    (vb : S) :
    eval₂Hom g y (mvPolynomialInProof_152 𝓜 c T vb) =
        -g vb * (derivationInProof_2 (g ∘ c) (fun i => g (T i) + y (.inr i)) 𝓜.dl -
      derivationInProof_2 (g ∘ c) (g ∘ T) 𝓜.dl) * (g vb + y (.inl ())) := by
  simp only [mvPolynomialInProof_152, map_mul, map_neg, map_sub, map_add, wittVectorEqDerivation, Function.comp_def,
      eval₂Hom_C,
    eval₂Hom_X']

end EvalMvPolynomialCondition

section Point
variable {p : ℕ} [Fact p.Prime] {γ Φ B : Type} {s : ℕ} (𝓜 : ModelInProof γ s Φ B)

theorem addIffWittVector {A : Type} [CommRing A] (m : ℕ) (a b : WittVector p A) :
    rowInProof (m + 1) a b ↔ WittVector.truncate (m + 1) a = WittVector.truncate (m + 1) b := by
  rw [WittVectorDegrees.wittVectorIffCoeff]
  exact ⟨fun h j hj => h j (Nat.lt_succ_of_le hj), fun h j hj => h j (Nat.le_of_lt_succ hj)⟩

theorem existsWittVectorIsPoint (lift : PolynomialMonicCondition_2) {A : Type} [CommRing A] [CharP A p] (m : ℕ)
    {c : γ → WittVector p A}
    {T ε : Fin s → WittVector p A} {Θ η η' : WittVector p A} {v : Φ → WittVector p A} (b e : Φ)
    (hP : IsPointInProof 𝓜 c T Θ v) (hinv : ∀ f, v f * v (𝓜.inv f) = 1) (hb : v b * derivationInProof_2 c T 𝓜.dl = 1)
    (he : v e * evalDerivation c T Θ (Polynomial.derivative 𝓜.W) = 1)
    (isNilpotentInProof_21 : ∀ i, IsNilpotent ((ε i).coeff 0)) (isNilpotentCoeff_2 : IsNilpotent (η.coeff 0))
    (hη : WittVector.truncate (m + 1) η =
        WittVector.truncate (m + 1) (-v e * (evalDerivation c (fun i => T i + ε i)
      (Θ + η) 𝓜.W - evalDerivation c T Θ 𝓜.W - evalDerivation c T Θ (Polynomial.derivative 𝓜.W) * η)))
    (existsCongr : WittVector.truncate (m + 1) η' = WittVector.truncate (m + 1)
      (-v b * (derivationInProof_2 c (fun i => T i + ε i) 𝓜.dl - derivationInProof_2 c T 𝓜.dl) * (v b + η'))) :
    ∃ (carrierInProof : WittVector p A) (v' : Φ → WittVector p A), IsPointInProof 𝓜 c (T + ε) carrierInProof v' ∧
      ∀ f, rowInProof (m + 1) (v' f) (v f * (1 + matrixZMod 𝓜 c T Θ (v b) v ε η η' f)) := by
  set tr : WittVector p A →+* TruncatedWittVector p (m + 1) A := WittVector.truncate (m + 1)
  set x : Fin s → WittVector p A := fun i => T i + ε i with hx
  have cc : ∀ w : WittVector p A, WittVector.constantCoeff w = w.coeff 0 := fun _ => rfl
  have h0 : ∀ i, WittVector.constantCoeff (x i) - WittVector.constantCoeff (T i) ∈ nilradical A :=
      fun i => by
    rw [hx, map_add, add_sub_cancel_left, cc]; exact mem_nilradical.2 (isNilpotentInProof_21 i)
  have hFrameIdentity_4 : WittVector.constantCoeff (Θ + η) - WittVector.constantCoeff Θ ∈ nilradical A := by
    rw [map_add, add_sub_cancel_left, cc]; exact mem_nilradical.2 isNilpotentCoeff_2
  have hValueNeZero_26 : IsUnit (WittVector.constantCoeff (derivationInProof_2 c x 𝓜.dl)) := by
    have h := derivationMemI (nilradical A) (WittVector.constantCoeff ∘ c)
        (x := WittVector.constantCoeff ∘ x)
      (x' := WittVector.constantCoeff ∘ T) h0 𝓜.dl
    rw [← wittVectorEqDerivation, ← wittVectorEqDerivation] at h
    have := (mem_nilradical.1 h).isUnit_add_left_of_commute (hP.1.map WittVector.constantCoeff)
        (Commute.all _ _)
    rwa [add_sub_cancel] at this
  have hD : rowInProof (m + 1) ((Polynomial.C (derivationInProof_2 c x 𝓜.dl) * Polynomial.X - 1).eval
      (v b + η')) 0 := by
    rw [addIffWittVector]
    simp only [Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X,
      Polynomial.eval_one, map_sub, map_mul, map_one, map_zero, map_add]
    have hb' := congrArg tr hb
    simp only [map_mul, map_one] at hb'
    simp only [map_mul, map_neg, map_sub, map_add] at existsCongr
    linear_combination (tr (derivationInProof_2 c T 𝓜.dl)) * existsCongr +
      (1 - (tr (derivationInProof_2 c x 𝓜.dl) - tr (derivationInProof_2 c T 𝓜.dl)) * (tr (v b) + tr η')) * hb'
  have hValuationEqOne : IsUnit (((Polynomial.derivative
      (Polynomial.C (derivationInProof_2 c x 𝓜.dl) * Polynomial.X - 1)).eval
      (v b + η')).coeff 0) := by
    simp only [Polynomial.derivative_sub, Polynomial.derivative_mul, Polynomial.derivative_C,
        zero_mul,
      Polynomial.derivative_X, mul_one, zero_add, Polynomial.derivative_one, sub_zero,
          Polynomial.eval_C]
    exact hValueNeZero_26
  obtain ⟨d, hd, hFinrankIdentity_4⟩ := lift p A (m + 1) _ _ (Nat.succ_pos m) hD hValuationEqOne
  have hd1Impl : derivationInProof_2 c x 𝓜.dl * d = 1 := by
    simpa [sub_eq_zero] using hd
  have hW : rowInProof (m + 1) ((𝓜.W.map (derivationInProof_2 c x)).eval (Θ + η)) 0 := by
    rw [addIffWittVector, Polynomial.eval_map, map_zero]
    change tr (evalDerivation c x (Θ + η) 𝓜.W) = 0
    have hPolynomialGtAlgebraMap := congrArg tr hP.2.1
    have heImpl := congrArg tr he
    simp only [map_mul, map_one, map_zero] at hPolynomialGtAlgebraMap heImpl
    simp only [map_mul, map_neg, map_sub] at hη
    linear_combination (tr (evalDerivation c T Θ (Polynomial.derivative 𝓜.W))) * hη -
      (tr (evalDerivation c x (Θ + η) 𝓜.W)) * heImpl +
      (tr (v e) * tr (evalDerivation c T Θ (Polynomial.derivative 𝓜.W))) * hPolynomialGtAlgebraMap +
      (tr (evalDerivation c T Θ (Polynomial.derivative 𝓜.W)) * tr η) * heImpl
  have hIsUnitEqBy : IsUnit (((Polynomial.derivative (𝓜.W.map (derivationInProof_2 c x))).eval (Θ + η)).coeff 0) := by
    rw [Polynomial.derivative_map, Polynomial.eval_map]
    change IsUnit (WittVector.constantCoeff (evalDerivation c x (Θ + η) (Polynomial.derivative 𝓜.W)))
    have h := evalDerivationMemI (nilradical A) (WittVector.constantCoeff ∘ c)
        (x := WittVector.constantCoeff ∘ x)
      (x' := WittVector.constantCoeff ∘ T) h0 hFrameIdentity_4 (Polynomial.derivative 𝓜.W)
    rw [← elimIdentity, ← elimIdentity] at h
    have hu : IsUnit (evalDerivation c T Θ (Polynomial.derivative 𝓜.W)) :=
        IsUnit.of_mul_eq_one_right (v e) he
    have := (mem_nilradical.1 h).isUnit_add_left_of_commute (hu.map WittVector.constantCoeff)
        (Commute.all _ _)
    rwa [add_sub_cancel] at this
  obtain ⟨carrierInProof, hCarrierBound, hCarrierLift⟩ := lift p A (m + 1) _ _ (Nat.succ_pos m) hW hIsUnitEqBy
  rw [Polynomial.eval_map] at hCarrierBound
  refine ⟨carrierInProof, fun f => d * evalDerivation c x carrierInProof (𝓜.el f), ⟨IsUnit.of_mul_eq_one d hd1Impl, hCarrierBound, fun f => ?_⟩,
      fun f => ?_⟩
  · change derivationInProof_2 c x 𝓜.dl * (d * evalDerivation c x carrierInProof (𝓜.el f)) = evalDerivation c x carrierInProof (𝓜.el f)
    rw [← mul_assoc, hd1Impl, one_mul]
  · rw [addIffWittVector] at hFinrankIdentity_4 hCarrierLift ⊢
    have hOneIdentity_13 : tr (evalDerivation c x carrierInProof (𝓜.el f)) = tr (evalDerivation c x (Θ + η) (𝓜.el f)) := by
      rw [elimIdentity, elimIdentity, hCarrierLift]
    have hinv' := congrArg tr (hinv f)
    have hPf := congrArg tr (hP.2.2 f)
    have hb' := congrArg tr hb
    simp only [map_mul, map_one] at hinv' hPf hb'
    rw [map_mul, hFinrankIdentity_4, hOneIdentity_13]
    simp only [matrixZMod, ← hx, map_mul, map_add, map_sub, map_one]
    linear_combination (-(tr (evalDerivation c x (Θ + η) (𝓜.el f)) * (tr (v b) + tr η')) +
      tr (evalDerivation c T Θ (𝓜.el f)) * tr (v b)) * hinv' + (-tr (v b)) * hPf + tr (v f) * hb'

end Point

section Weight
variable {p : ℕ} [Fact p.Prime]

def depInProof_28 (p : ℕ) (S : Type) [CommRing S] (κ : Type) (n : ℕ) : WittVectorDegrees.MulCompatibleAddSubgroups (idealMvPowerSeries S fun _ : κ => n) :=
  WittVectorDegrees.mvPolynomialInProof_14 S fun v => -(depInProof_2 p v : ℤ)

theorem pMemDep_2 {S κ : Type} [CommRing S] {n : ℕ} (P : idealMvPowerSeries S fun _ : κ => n) :
    P ∈ (depInProof_28 p S κ n).F 0 := by
  have := (WittVectorDegrees.mvPolynomialIff_3 (R := S) (w := depInProof_2 p) (s := 0) (P := P)).2 fun a _ =>
      Nat.zero_le _
  simpa [depInProof_28] using this

theorem pMemDep_3 {S κ : Type} [CommRing S] [Fintype κ] [DecidableEq κ] {m j : ℕ}
    {P : idealMvPowerSeries S fun _ : κ => m + 1} (h : P ∈ submoduleDep_3 p (fun _ : κ => m + 1) S 1 ((p : ℝ) ^ j / p ^ m)) :
    P ∈ (depInProof_28 p S κ (m + 1)).F (-1 * (p : ℤ) ^ j) := by
  have hw : WittVectorDegrees.SupportFinsuppCondition (depInProof_2 p) (p ^ j) P := fun a ha => by
    have h1 : (p : ℝ) ^ j / p ^ m ≤ asIdealEqP p 1 a :=
        ((mem_restrictSupport_iff _).1 h) (Finset.mem_coe.2 ha)
    have h2 := powEqFinsupp (p := p) a
    have hp : (0 : ℝ) < p := Nat.cast_pos.2 (Fact.out : p.Prime).pos
    have key : (p : ℝ) ^ j / p ^ m * p ^ (m + 1) = p ^ j * p := by field_simp; ring
    have h3 : (p : ℝ) ^ j * p ≤ (Finsupp.weight (depInProof_2 p) a : ℝ) * p := by
      rw [← key, ← h2]; exact mul_le_mul_of_nonneg_right h1 (by positivity)
    exact_mod_cast le_of_mul_le_mul_right h3 hp
  have := (WittVectorDegrees.mvPolynomialIff_3 (R := S) (w := depInProof_2 p) (s := p ^ j)).2 hw
  simpa [depInProof_28] using this

theorem aevalIdentityMemDep_2 {S κ : Type} [CommRing S] {m j : ℕ} (i : κ) (hj : j ≤ m) :
    (aevalIdentity p (fun _ : κ => m + 1) S i).coeff j ∈ (depInProof_28 p S κ (m + 1)).F (-1 * (p : ℤ) ^ j) := by
  have h : (aevalIdentity p (fun _ : κ => m + 1) S i).coeff j = X ⟨(i, j), Nat.lt_succ_of_le hj⟩ := by
    simp [aevalIdentity, hj]
  rw [h]
  have := WittVectorDegrees.mvPolynomialMembership_2 (R := S) (fun v : elimInr (fun _ : κ => m + 1) => -(depInProof_2 p v : ℤ))
      ⟨(i, j), Nat.lt_succ_of_le hj⟩
  simpa [depInProof_2, depInProof_28] using this

theorem wittVectorIdentity_10 {S A κ : Type} [CommRing S] [CommRing A] {m : ℕ} (g : S →+* A)
    (ε : κ → WittVector p A) (i : κ) :
    WittVector.truncate (m + 1) (WittVector.map
        (eval₂Hom g fun x : elimInr (fun _ : κ => m + 1) => (ε x.1.1).coeff x.1.2)
      (aevalIdentity p (fun _ : κ => m + 1) S i)) = WittVector.truncate (m + 1) (ε i) := by
  refine WittVectorDegrees.wittVectorIffCoeff.2 fun j hj => ?_
  rw [WittVector.map_coeff]
  have h : (aevalIdentity p (fun _ : κ => m + 1) S i).coeff j = X ⟨(i, j), Nat.lt_succ_of_le hj⟩ := by
    simp [aevalIdentity, hj]
  rw [h]
  exact eval₂Hom_X' _ _ _

theorem isNilpotentCoeff {A κ K : Type} [CommRing A] [Field K] [Algebra K A] [Fintype κ]
    [DecidableEq κ]
    {m t : ℕ} (ε : Pt p κ A) (hε : ∀ J : ProjectiveVarietiesCondition fun _ : κ => m + 1, (t : ℝ) ≤ asIdealEqP p 1 J →
        ev K _ ε (monomial J 1) = 0)
    (x : elimInr (fun _ : κ => m + 1)) : IsNilpotent ((ε x.1.1).coeff x.1.2) := by
  refine ⟨t * p ^ (m + 1), ?_⟩
  have hdegImpl : (t : ℝ) ≤ asIdealEqP p 1 (Finsupp.single x (t * p ^ (m + 1))) := by
    have h2 := powEqFinsupp (p := p) (Finsupp.single x (t * p ^ (m + 1)))
    have hw : Finsupp.weight (depInProof_2 p) (Finsupp.single x (t * p ^ (m + 1))) =
        t * p ^ (m + 1) * p ^ x.1.2 := by
      rw [Finsupp.weight_apply, Finsupp.sum_single_index (by simp)]
      simp [depInProof_2, smul_eq_mul]
    rw [hw] at h2
    push_cast at h2
    have hp1 : (1 : ℝ) ≤ p := by exact_mod_cast (Fact.out : p.Prime).one_lt.le
    have hpn : (0 : ℝ) < (p : ℝ) ^ (m + 1) := by positivity
    have hdeq : asIdealEqP p 1 (Finsupp.single x (t * p ^ (m + 1))) = t * ((p : ℝ) ^ x.1.2 * p) := by
      apply mul_right_cancel₀ hpn.ne'
      rw [h2]; ring
    rw [hdeq]
    exact le_mul_of_one_le_right (Nat.cast_nonneg t)
        (one_le_mul_of_one_le_of_one_le (one_le_pow₀ hp1) hp1)
  have h0 := hε _ hdegImpl
  simp only [ev, aeval_monomial, map_one, one_mul] at h0
  rwa [Finsupp.prod_single_index (by simp)] at h0

end Weight

end Arithmetic.V.WittTaylorExpansion.EvalAddOfSqEqZeroIdealsTheory
