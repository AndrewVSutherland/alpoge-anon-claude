import P.AbcPolynomialMethod.GrowthSteps.MvPolynomial
import P.AbcPolynomialMethod.GrowthSteps.WittVectorWittVector

noncomputable section

namespace ExplicitBounds.WittVectorMonotoneTheory
open ArithmeticProofFramework ArithmeticProofFramework.PrimePowerModules.WittCoordinatePolynomials MvPolynomial

section natCastNonneg_2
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

def depInProof_28 (p : ℕ) (S : Type) [CommRing S] (κ : Type) (n : ℕ) : WittVectorDegrees.MulCompatibleAddSubgroups (idealMvPowerSeries S fun _ : κ => n) :=
  WittVectorDegrees.mvPolynomialInProof_14 S fun v => -depInProof_2 p v

omit [Fact p.Prime] in
private theorem finsuppIdentity_98 {ι : Type} {dep : ι → ℕ} (a : ProjectiveVarietiesCondition dep) :
    Finsupp.weight (fun v : elimInr dep => -depInProof_2 p v) a = -Finsupp.weight (depInProof_2 p) a := by
  simp only [Finsupp.weight_apply, Finsupp.sum, smul_neg, Finset.sum_neg_distrib]

omit [Fact p.Prime] in
theorem pMemDep_2 {S κ : Type} [CommRing S] {n : ℕ} (P : idealMvPowerSeries S fun _ : κ => n) :
    P ∈ (depInProof_28 p S κ n).F 0 := by
  refine WittVectorDegrees.mvPolynomialIffSupport.2 fun a _ => ?_
  rw [finsuppIdentity_98, neg_nonpos]
  exact finsuppNonneg a

theorem pMemDep_3 {S κ : Type} [CommRing S] [Finite κ] {m j : ℕ}
    {P : idealMvPowerSeries S fun _ : κ => m + 1} (h : P ∈ submoduleDep_3 p (fun _ : κ => m + 1) S 1 ((p : ℝ) ^ j / p ^ m)) :
    P ∈ (depInProof_28 p S κ (m + 1)).F (-1 * (p : ℤ) ^ j) := by
  refine WittVectorDegrees.mvPolynomialIffSupport.2 fun a ha => ?_
  have hp : (0 : ℝ) < p := Nat.cast_pos.2 (Fact.out : p.Prime).pos
  have h1 : (p : ℝ) ^ j / p ^ m ≤ asIdealEqP p 1 a :=
    (mem_restrictSupport_iff _).1 h (Finset.mem_coe.2 ha)
  have h2 : (p : ℝ) ^ j * p ≤ p * Finsupp.weight (depInProof_2 p) a := by
    rw [← powEqFinsupp]
    calc (p : ℝ) ^ j * p = p ^ j / p ^ m * p ^ (m + 1) := by field_simp; ring
      _ ≤ asIdealEqP p 1 a * p ^ (m + 1) := by gcongr
  have h3 : (p : ℝ) ^ j ≤ Finsupp.weight (depInProof_2 p) a :=
    le_of_mul_le_mul_left (by linarith) hp
  have h4 : (p : ℤ) ^ j ≤ Finsupp.weight (depInProof_2 p) a := by exact_mod_cast h3
  rw [finsuppIdentity_98]
  linarith

omit [Fact p.Prime] in
theorem aevalIdentityMemDep_2 {S κ : Type} [CommRing S] {m j : ℕ} (i : κ) (hj : j ≤ m) :
    (aevalIdentity p (fun _ : κ => m + 1) S i).coeff j ∈ (depInProof_28 p S κ (m + 1)).F (-1 * (p : ℤ) ^ j) := by
  have h : (aevalIdentity p (fun _ : κ => m + 1) S i).coeff j = X ⟨(i, j), Nat.lt_succ_of_le hj⟩ := by
    simp [aevalIdentity, hj]
  rw [h]
  simpa [depInProof_2, depInProof_28] using
    WittVectorDegrees.mvPolynomialMembership_2 (R := S) (fun v : elimInr (fun _ : κ => m + 1) => -depInProof_2 p v)
      ⟨(i, j), Nat.lt_succ_of_le hj⟩

theorem wittVectorIdentity_10 {S A κ : Type} [CommRing S] [CommRing A] {m : ℕ} (g : S →+* A)
    (ε : κ → WittVector p A) (i : κ) :
    WittVector.truncate (m + 1)
        (WittVector.map (eval₂Hom g fun x : elimInr (fun _ : κ => m + 1) => (ε x.1.1).coeff x.1.2)
          (aevalIdentity p (fun _ : κ => m + 1) S i)) = WittVector.truncate (m + 1) (ε i) := by
  refine WittVectorDegrees.wittVectorIffCoeff.2 fun j hj => ?_
  have h : (aevalIdentity p (fun _ : κ => m + 1) S i).coeff j = X ⟨(i, j), Nat.lt_succ_of_le hj⟩ := by
    simp [aevalIdentity, hj]
  rw [WittVector.map_coeff, h]
  exact eval₂Hom_X' _ _ _

theorem isNilpotentCoeff {A κ K : Type} [CommRing A] [Field K] [Algebra K A] [Finite κ]
    {m t : ℕ} (ε : Pt p κ A)
    (hε : ∀ J : ProjectiveVarietiesCondition fun _ : κ => m + 1, (t : ℝ) ≤ asIdealEqP p 1 J → ev K _ ε (monomial J 1) = 0)
    (x : elimInr (fun _ : κ => m + 1)) : IsNilpotent ((ε x.1.1).coeff x.1.2) := by
  refine ⟨t * p ^ (m + 1), ?_⟩
  have hp1 : (1 : ℝ) ≤ p := by exact_mod_cast (Fact.out : p.Prime).one_lt.le
  have hdegImpl : (t : ℝ) ≤ asIdealEqP p 1 (Finsupp.single x (t * p ^ (m + 1))) := by
    have h := powEqFinsupp (p := p) (m + 1) (Finsupp.single x (t * p ^ (m + 1)))
    rw [Finsupp.weight_apply, Finsupp.sum_single_index (by simp), nsmul_eq_mul, depInProof_2] at h
    push_cast at h
    have hd : asIdealEqP p 1 (Finsupp.single x (t * p ^ (m + 1))) = t * (p * p ^ x.1.2) := by
      apply mul_right_cancel₀ (pow_pos (by linarith : (0 : ℝ) < p) (m + 1)).ne'
      rw [h]; ring
    rw [hd]
    exact le_mul_of_one_le_right t.cast_nonneg
      (one_le_mul_of_one_le_of_one_le hp1 (one_le_pow₀ hp1))
  have h0 := hε _ hdegImpl
  simp only [ev, aeval_monomial, map_one, one_mul] at h0
  rwa [Finsupp.prod_single_index (by simp)] at h0

end natCastNonneg_2

def supportSup_3 {σ : Type} (a : Polynomial (MvPolynomial σ ℤ)) : ℕ :=
  a.support.sup fun k => (a.coeff k).totalDegree + k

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

def idealInProof_14 {R : Type} [CommRing R] (𝔉 : WittVectorDegrees.MulCompatibleAddSubgroups R) (htop : ∀ a, a ∈ 𝔉.F 0) (x : ℤ) : Ideal R where
  carrier := 𝔉.F x
  zero_mem' := zero_mem _
  add_mem' := add_mem
  smul_mem' := fun c a ha => by simpa using 𝔉.mul (htop c) ha

section evaluation
variable {γ ι B B' : Type} [CommRing B] [CommRing B']

theorem wittVectorEqDerivation (g : B →+* B') (c : γ → B) (x : ι → B) (Q : MvPolynomial (γ ⊕ ι) ℤ) :
    g (mvPolynomialInProof_13 c x Q) = mvPolynomialInProof_13 (g ∘ c) (g ∘ x) Q := by
  change (g.comp (eval₂Hom (Int.castRingHom B) (Sum.elim c x))) Q = _
  rw [comp_eval₂Hom, RingHom.ext_int (g.comp (Int.castRingHom B)) (Int.castRingHom B')]
  have : (fun i => g (Sum.elim c x i)) = Sum.elim (g ∘ c) (g ∘ x) :=
    funext fun i => by cases i <;> rfl
  rw [this]
  rfl

theorem elimIdentity (g : B →+* B') (c : γ → B) (x : ι → B) (Θ : B)
    (a : Polynomial (MvPolynomial (γ ⊕ ι) ℤ)) :
    g (evalMvPolynomial c x Θ a) = evalMvPolynomial (g ∘ c) (g ∘ x) (g Θ) a := by
  rw [evalMvPolynomial, Polynomial.hom_eval₂, evalMvPolynomial]
  congr 1
  exact RingHom.ext fun Q => wittVectorEqDerivation g c x Q

private theorem derivationMemTotalDegree (𝔉 : WittVectorDegrees.MulCompatibleAddSubgroups B) (monotoneInProof_94 : Monotone 𝔉.F) {c : γ → B} {x : ι → B}
    (hc : ∀ g, c g ∈ 𝔉.F 1) (hx : ∀ i, x i ∈ 𝔉.F 1) (Q : MvPolynomial (γ ⊕ ι) ℤ) :
    mvPolynomialInProof_13 c x Q ∈ 𝔉.F Q.totalDegree := by
  rw [mvPolynomialInProof_13, coe_eval₂Hom, eval₂_eq]
  refine sum_mem fun a ha => ?_
  have hvImpl : ∀ v, Sum.elim c x v ∈ 𝔉.F 1 := fun v => by cases v <;> simp [hc, hx]
  have h := 𝔉.mul (WittVectorDegrees.MulCompatibleAddSubgroups.natAbsMvPolynomial 𝔉 (Q.coeff a))
    (WittVectorDegrees.MulCompatibleAddSubgroups.inlMemInr 𝔉 fun i (_ : i ∈ a.support) => WittVectorDegrees.MulCompatibleAddSubgroups.pow 𝔉 (hvImpl i) (a i))
  refine monotoneInProof_94 ?_ (by simpa using h)
  have := le_totalDegree ha
  rw [Finsupp.sum] at this
  exact_mod_cast this

private theorem evalDerivationMemSupportSup (𝔉 : WittVectorDegrees.MulCompatibleAddSubgroups B) (monotoneInProof_94 : Monotone 𝔉.F) {c : γ → B} {x : ι → B} {Θ : B}
    (hc : ∀ g, c g ∈ 𝔉.F 1) (hx : ∀ i, x i ∈ 𝔉.F 1) (hΘ : Θ ∈ 𝔉.F 1)
    (a : Polynomial (MvPolynomial (γ ⊕ ι) ℤ)) :
    evalMvPolynomial c x Θ a ∈ 𝔉.F (supportSup_3 a) := by
  rw [evalMvPolynomial, Polynomial.eval₂_eq_sum, Polynomial.sum_def]
  refine sum_mem fun k hk => monotoneInProof_94 ?_ (𝔉.mul (derivationMemTotalDegree 𝔉 monotoneInProof_94 hc hx (a.coeff k))
    (by simpa using WittVectorDegrees.MulCompatibleAddSubgroups.pow 𝔉 hΘ k))
  exact_mod_cast Finset.le_sup (f := fun k => (a.coeff k).totalDegree + k) hk

private theorem derivationMemI (I : Ideal B) (c : γ → B) {x x' : ι → B} (hx : ∀ i, x i - x' i ∈ I)
    (Q : MvPolynomial (γ ⊕ ι) ℤ) : mvPolynomialInProof_13 c x Q - mvPolynomialInProof_13 c x' Q ∈ I := by
  have h : Ideal.Quotient.mk I ∘ x = Ideal.Quotient.mk I ∘ x' :=
    funext fun i => Ideal.Quotient.eq.2 (hx i)
  rw [← Ideal.Quotient.eq, wittVectorEqDerivation, wittVectorEqDerivation, h]

private theorem evalDerivationMemI (I : Ideal B) (c : γ → B) {x x' : ι → B} {Θ carrierInProof : B}
    (hx : ∀ i, x i - x' i ∈ I) (hΘ : Θ - carrierInProof ∈ I) (a : Polynomial (MvPolynomial (γ ⊕ ι) ℤ)) :
    evalMvPolynomial c x Θ a - evalMvPolynomial c x' carrierInProof a ∈ I := by
  have h : Ideal.Quotient.mk I ∘ x = Ideal.Quotient.mk I ∘ x' :=
    funext fun i => Ideal.Quotient.eq.2 (hx i)
  rw [← Ideal.Quotient.eq, elimIdentity, elimIdentity, h, Ideal.Quotient.eq.2 hΘ]

private theorem inrMembership_5 {ν κ A : Type} [CommRing A] [Fintype ν] (k : κ) :
    (X (.inr k) : MvPolynomial (ν ⊕ κ) A) ∈ idealMvPolynomial_36 ν κ A := by
  classical
  intro a ha
  rw [mem_support_iff, coeff_X] at ha
  split_ifs at ha with h
  · exact .inl ⟨k, by simp [← h]⟩
  · exact absurd rfl ha

private theorem inlMembership_5 {ν κ A : Type} [CommRing A] [Fintype ν] (u : ν) :
    (X (.inl u) : MvPolynomial (ν ⊕ κ) A) ^ 2 ∈ idealMvPolynomial_36 ν κ A := by
  classical
  intro a ha
  rw [X_pow_eq_monomial, mem_support_iff, coeff_monomial] at ha
  split_ifs at ha with h
  · subst h
    refine .inr ?_
    calc 2 = (Finsupp.single (Sum.inl u : ν ⊕ κ) 2) (.inl u) := by simp
      _ ≤ ∑ l, (Finsupp.single (Sum.inl u : ν ⊕ κ) 2) (.inl l) :=
        Finset.single_le_sum (f := fun l => (Finsupp.single (Sum.inl u : ν ⊕ κ) 2) (.inl l))
          (fun _ _ => Nat.zero_le _) (Finset.mem_univ u)
  · exact absurd rfl ha

private theorem evalDerivationMembership {ν κ A : Type} [CommRing A] [Fintype ν] (u : ν)
    (c : γ → MvPolynomial (ν ⊕ κ) A) (x : ι → MvPolynomial (ν ⊕ κ) A)
    (Θ : MvPolynomial (ν ⊕ κ) A) (a : Polynomial (MvPolynomial (γ ⊕ ι) ℤ)) :
    evalMvPolynomial c x (Θ + X (.inl u)) a - evalMvPolynomial c x Θ a -
      evalMvPolynomial c x Θ (Polynomial.derivative a) * X (.inl u) ∈ idealMvPolynomial_36 ν κ A := by
  rw [← Ideal.Quotient.eq_zero_iff_mem]
  have hy : Ideal.Quotient.mk (idealMvPolynomial_36 ν κ A) (X (.inl u)) ^ 2 = 0 := by
    rw [← map_pow, Ideal.Quotient.eq_zero_iff_mem]; exact inlMembership_5 u
  rw [map_sub, map_sub, map_mul, elimIdentity, elimIdentity, elimIdentity, map_add]
  simp only [evalMvPolynomial, ← Polynomial.eval_map]
  rw [Polynomial.eval_add_of_sq_eq_zero _ _ _ hy, Polynomial.derivative_map]
  ring

end evaluation

section equations
variable {γ Φ B : Type} {s : ℕ} (𝓜 : SharpInequalityReduction.MvPolynomialPolynomialRootClsData γ s Φ B)

def maxSupportSup : ℕ :=
  max (1 + max (supportSup_3 𝓜.W) (supportSup_3 (Polynomial.derivative 𝓜.W)))
    (2 + 𝓜.dl.totalDegree)

def univSup_7 [Fintype Φ] : ℕ :=
  Finset.univ.sup (fun f => supportSup_3 (𝓜.el f)) + 2 + 2 * maxSupportSup 𝓜

variable {S : Type} [CommRing S]

def mvPolynomialInProof_144 (c : γ → S) (T : Fin s → S) (Θ matrixInProof_91 : S) : MvPolynomial (Unit ⊕ Fin s) S :=
  -C matrixInProof_91 * (evalMvPolynomial (C ∘ c) (fun i => C (T i) + X (.inr i)) (C Θ + X (.inl ())) 𝓜.W -
    evalMvPolynomial (C ∘ c) (C ∘ T) (C Θ) 𝓜.W -
    evalMvPolynomial (C ∘ c) (C ∘ T) (C Θ) (Polynomial.derivative 𝓜.W) * X (.inl ()))

def mvPolynomialInProof_152 (c : γ → S) (T : Fin s → S) (vb : S) : MvPolynomial (Unit ⊕ Fin s) S :=
  -C vb * (mvPolynomialInProof_13 (C ∘ c)
      (fun i => C (T i) + X (.inr i)) 𝓜.dl - mvPolynomialInProof_13 (C ∘ c) (C ∘ T) 𝓜.dl) *
    (C vb + X (.inl ()))

def matrixZMod (c : γ → S) (T : Fin s → S) (Θ vb : S) (v : Φ → S) (ε : Fin s → S) (η η' : S) (f : Φ) :
    S :=
  v (𝓜.inv f) *
    (evalMvPolynomial c
        (fun i => T i + ε i) (Θ + η) (𝓜.el f) * (vb + η') - evalMvPolynomial c T Θ (𝓜.el f) * vb)

theorem mvPolynomialMembership_10 (c : γ → S) (T : Fin s → S) (Θ matrixInProof_91 : S) :
    mvPolynomialInProof_144 𝓜 c T Θ matrixInProof_91 ∈ idealMvPolynomial_36 Unit (Fin s) S := by
  have h1 := evalDerivationMemI (idealMvPolynomial_36 Unit (Fin s) S) (C ∘ c)
    (x := fun i => C (T i) + X (.inr i)) (x' := C ∘ T) (Θ := C Θ + X (.inl ()))
    (carrierInProof := C Θ + X (.inl ()))
    (fun i => by simpa using inrMembership_5 (ν := Unit) (A := S) i) (by simp) 𝓜.W
  have h2 := evalDerivationMembership (κ := Fin s) () (C ∘ c) (C ∘ T) (C Θ) 𝓜.W
  rw [mvPolynomialInProof_144]
  convert Ideal.mul_mem_left _ (-C matrixInProof_91) (add_mem h1 h2) using 2
  ring

theorem mvPolynomialMembership_8 (c : γ → S) (T : Fin s → S) (vb : S) :
    mvPolynomialInProof_152 𝓜 c T vb ∈ idealMvPolynomial_36 Unit (Fin s) S := by
  have h := derivationMemI (idealMvPolynomial_36 Unit (Fin s) S) (C ∘ c)
    (x := fun i => C (T i) + X (.inr i)) (x' := C ∘ T)
    (fun i => by simpa using inrMembership_5 (ν := Unit) (A := S) i) 𝓜.dl
  exact Ideal.mul_mem_right _ _ (Ideal.mul_mem_left _ _ h)

section dimInProof
variable (𝔉 : WittVectorDegrees.MulCompatibleAddSubgroups S) (monotoneInProof_94 : Monotone 𝔉.F) {c : γ → S} {T : Fin s → S}
include monotoneInProof_94

theorem mvPolynomialMembership_11 (hc : ∀ g, c g ∈ 𝔉.F 1) (hT : ∀ i, T i ∈ 𝔉.F 1) {Θ matrixInProof_91 : S}
    (hΘ : Θ ∈ 𝔉.F 1) (hMatrixMembership : matrixInProof_91 ∈ 𝔉.F 1) :
    mvPolynomialInProof_144 𝓜 c T Θ matrixInProof_91 ∈ (mvPolynomialInProof_29 𝔉 0).F (maxSupportSup 𝓜) := by
  have hm := monotoneMvPolynomial_2 monotoneInProof_94 (σ := Unit ⊕ Fin s) 0
  have hX : ∀ v, (X v : MvPolynomial (Unit ⊕ Fin s) S) ∈ (mvPolynomialInProof_29 𝔉 0).F 1 :=
    fun v => hm zero_le_one (mvPolynomialMembership_3 v (by simp))
  have hC : ∀ {z}, z ∈ 𝔉.F 1 → (C z : MvPolynomial (Unit ⊕ Fin s) S) ∈ (mvPolynomialInProof_29 𝔉 0).F 1 :=
    mvPolynomialMembership_4 0
  have hc' : ∀ g, (C ∘ c) g ∈ (mvPolynomialInProof_29 𝔉 0).F 1 := fun g => hC (hc g)
  have h1 := evalDerivationMemSupportSup _ hm hc' (fun i => add_mem (hC (hT i)) (hX (.inr i)))
    (add_mem (hC hΘ) (hX (.inl ()))) 𝓜.W
  have h2 := evalDerivationMemSupportSup _ hm hc' (fun i => hC (hT i)) (hC hΘ) 𝓜.W
  have h3 := (mvPolynomialInProof_29 𝔉 0).mul
    (evalDerivationMemSupportSup _ hm hc' (fun i => hC (hT i)) (hC hΘ) (Polynomial.derivative 𝓜.W))
    (mvPolynomialMembership_3 (Φ := 𝔉) (w := 0) (x := 0) (.inl ()) (by simp))
  have hle := le_max_left (supportSup_3 𝓜.W : ℤ) (supportSup_3 (Polynomial.derivative 𝓜.W))
  have h4 := sub_mem (sub_mem (hm hle h1) (hm hle h2)) (hm (by simp) h3)
  refine hm ?_ ((mvPolynomialInProof_29 𝔉 0).mul (neg_mem (hC hMatrixMembership)) h4)
  simp only [maxSupportSup]
  push_cast
  omega

theorem mvPolynomialMembership_9 (hc : ∀ g, c g ∈ 𝔉.F 1) (hT : ∀ i, T i ∈ 𝔉.F 1) {vb : S}
    (hvb : vb ∈ 𝔉.F 1) : mvPolynomialInProof_152 𝓜 c T vb ∈ (mvPolynomialInProof_29 𝔉 0).F (maxSupportSup 𝓜) := by
  have hm := monotoneMvPolynomial_2 monotoneInProof_94 (σ := Unit ⊕ Fin s) 0
  have hX : ∀ v, (X v : MvPolynomial (Unit ⊕ Fin s) S) ∈ (mvPolynomialInProof_29 𝔉 0).F 1 :=
    fun v => hm zero_le_one (mvPolynomialMembership_3 v (by simp))
  have hC : ∀ {z}, z ∈ 𝔉.F 1 → (C z : MvPolynomial (Unit ⊕ Fin s) S) ∈ (mvPolynomialInProof_29 𝔉 0).F 1 :=
    mvPolynomialMembership_4 0
  have hc' : ∀ g, (C ∘ c) g ∈ (mvPolynomialInProof_29 𝔉 0).F 1 := fun g => hC (hc g)
  have h1 := derivationMemTotalDegree _ hm hc' (fun i => add_mem (hC (hT i)) (hX (.inr i))) 𝓜.dl
  have h2 := derivationMemTotalDegree _ hm hc' (fun i => hC (hT i)) 𝓜.dl
  refine hm ?_ ((mvPolynomialInProof_29 𝔉 0).mul ((mvPolynomialInProof_29 𝔉 0).mul (neg_mem (hC hvb)) (sub_mem h1 h2))
    (add_mem (hC hvb) (hX (.inl ()))))
  simp only [maxSupportSup]
  push_cast
  omega

theorem matrixZModMemSupportSup (hc : ∀ g, c g ∈ 𝔉.F 1) (hT : ∀ i, T i ∈ 𝔉.F 1) {Θ vb : S} {v : Φ → S}
    {ε : Fin s → S} {η η' : S} (hΘ : Θ ∈ 𝔉.F 1) (hvb : vb ∈ 𝔉.F 1) (hvImpl : ∀ f, v f ∈ 𝔉.F 1)
    (hε : ∀ i, ε i ∈ 𝔉.F 0) (hη : η ∈ 𝔉.F 0) (existsCongr : η' ∈ 𝔉.F 0) (f : Φ) :
    matrixZMod 𝓜 c T Θ vb v ε η η' f ∈ 𝔉.F (1 + (supportSup_3 (𝓜.el f) + 1)) := by
  have h1 := evalDerivationMemSupportSup 𝔉 monotoneInProof_94 hc (fun i => add_mem (hT i) (monotoneInProof_94 zero_le_one (hε i)))
    (add_mem hΘ (monotoneInProof_94 zero_le_one hη)) (𝓜.el f)
  have h2 := 𝔉.mul h1 (add_mem hvb (monotoneInProof_94 zero_le_one existsCongr))
  have h3 := 𝔉.mul (evalDerivationMemSupportSup 𝔉 monotoneInProof_94 hc hT hΘ (𝓜.el f)) hvb
  exact 𝔉.mul (hvImpl _) (sub_mem h2 h3)

end dimInProof

theorem matrixZModMemI (I : Ideal S) (c : γ → S) (T : Fin s → S) (Θ vb : S) (v : Φ → S)
    {ε : Fin s → S} {η η' : S} (hε : ∀ i, ε i ∈ I) (hη : η ∈ I) (existsCongr : η' ∈ I) (f : Φ) :
    matrixZMod 𝓜 c T Θ vb v ε η η' f ∈ I := by
  have h := evalDerivationMemI I c (x := fun i => T i + ε i) (x' := T) (Θ := Θ + η) (carrierInProof := Θ)
    (fun i => by simpa using hε i) (by simpa using hη) (𝓜.el f)
  have : matrixZMod 𝓜 c T Θ vb v ε η η' f = v (𝓜.inv f) *
      ((evalMvPolynomial c (fun i => T i + ε i) (Θ + η) (𝓜.el f) -
          evalMvPolynomial c T Θ (𝓜.el f)) * (vb + η') +
        evalMvPolynomial c T Θ (𝓜.el f) * η') := by
    rw [matrixZMod]; ring
  rw [this]
  exact I.mul_mem_left _ (add_mem (I.mul_mem_right _ h) (I.mul_mem_left _ existsCongr))

variable {S' : Type} [CommRing S']

theorem matrixZModIdentity_7 (g : S →+* S') (c : γ → S) (T : Fin s → S) (Θ vb : S) (v : Φ → S) (ε : Fin s → S)
    (η η' : S) (f : Φ) : g (matrixZMod 𝓜 c T Θ vb v ε η η' f) =
      matrixZMod 𝓜 (g ∘ c) (g ∘ T) (g Θ) (g vb) (g ∘ v) (g ∘ ε) (g η) (g η') f := by
  simp only [matrixZMod, map_mul, map_sub, map_add, elimIdentity, Function.comp_def]

theorem evalEqMatrix_2 (g : S →+* S') (y : Unit ⊕ Fin s → S') (c : γ → S) (T : Fin s → S)
    (Θ matrixInProof_91 : S) :
    eval₂Hom g y (mvPolynomialInProof_144 𝓜 c T Θ matrixInProof_91) =
      -g matrixInProof_91 * (evalMvPolynomial (g ∘ c) (fun i => g (T i) + y (.inr i)) (g Θ + y (.inl ())) 𝓜.W -
        evalMvPolynomial (g ∘ c) (g ∘ T) (g Θ) 𝓜.W -
        evalMvPolynomial (g ∘ c) (g ∘ T) (g Θ) (Polynomial.derivative 𝓜.W) * y (.inl ())) := by
  simp only [mvPolynomialInProof_144, map_mul, map_neg, map_sub, map_add, elimIdentity,
    Function.comp_def, eval₂Hom_C, eval₂Hom_X']

theorem evalEqDerivation_2 (g : S →+* S') (y : Unit ⊕ Fin s → S') (c : γ → S) (T : Fin s → S)
    (vb : S) :
    eval₂Hom g y (mvPolynomialInProof_152 𝓜 c T vb) =
      -g vb * (mvPolynomialInProof_13 (g ∘ c)
          (fun i => g (T i) + y (.inr i)) 𝓜.dl - mvPolynomialInProof_13 (g ∘ c) (g ∘ T) 𝓜.dl) *
        (g vb + y (.inl ())) := by
  simp only [mvPolynomialInProof_152, map_mul, map_neg, map_sub, map_add, wittVectorEqDerivation, Function.comp_def,
    eval₂Hom_C, eval₂Hom_X']

end equations

section point
variable {p : ℕ} [Fact p.Prime] {γ Φ B : Type} {s : ℕ} (𝓜 : SharpInequalityReduction.MvPolynomialPolynomialRootClsData γ s Φ B)

theorem existsWittVectorMatrixZMod {A : Type} [CommRing A] [CharP A p] (m : ℕ)
    {c : γ → WittVector p A} {T ε : Fin s → WittVector p A} {Θ η η' : WittVector p A}
    {v : Φ → WittVector p A} (b e : Φ) (hP : IsUnitMvPolynomialCondition_2 𝓜 c T Θ v)
    (hinv : ∀ f, v f * v (𝓜.inv f) = 1) (hb : v b * mvPolynomialInProof_13 c T 𝓜.dl = 1)
    (he : v e * evalMvPolynomial c T Θ (Polynomial.derivative 𝓜.W) = 1)
    (isNilpotentInProof_21 : ∀ i, IsNilpotent ((ε i).coeff 0)) (isNilpotentCoeff_2 : IsNilpotent (η.coeff 0))
    (hη : WittVector.truncate (m + 1) η = WittVector.truncate (m + 1)
      (-v e * (evalMvPolynomial c
          (fun i => T i + ε i) (Θ + η) 𝓜.W - evalMvPolynomial c T Θ 𝓜.W -
        evalMvPolynomial c T Θ (Polynomial.derivative 𝓜.W) * η)))
    (existsCongr : WittVector.truncate (m + 1) η' = WittVector.truncate (m + 1)
      (-v b * (mvPolynomialInProof_13 c
          (fun i => T i + ε i) 𝓜.dl - mvPolynomialInProof_13 c T 𝓜.dl) * (v b + η'))) :
    ∃ (carrierInProof : WittVector p A) (v' : Φ → WittVector p A), IsUnitMvPolynomialCondition_2 𝓜 c (T + ε) carrierInProof v' ∧
      ∀ f, SharpInequalityReduction.CoeffCondition_7 (m + 1) (v' f) (v f * (1 + matrixZMod 𝓜 c T Θ (v b) v ε η η' f)) := by
  set tr : WittVector p A →+* TruncatedWittVector p (m + 1) A := WittVector.truncate (m + 1)
  set x : Fin s → WittVector p A := fun i => T i + ε i with hx
  have cc : ∀ w : WittVector p A, WittVector.constantCoeff w = w.coeff 0 := fun _ => rfl
  have h0 : ∀ i, WittVector.constantCoeff (x i) - WittVector.constantCoeff (T i) ∈
      nilradical A := fun i => by
    rw [hx, map_add, add_sub_cancel_left, cc]; exact mem_nilradical.2 (isNilpotentInProof_21 i)
  have hFrameIdentity_4 : WittVector.constantCoeff (Θ + η) - WittVector.constantCoeff Θ ∈ nilradical A := by
    rw [map_add, add_sub_cancel_left, cc]; exact mem_nilradical.2 isNilpotentCoeff_2
  have hValueNeZero_26 : IsUnit (WittVector.constantCoeff (mvPolynomialInProof_13 c x 𝓜.dl)) := by
    have h := derivationMemI (nilradical A) (WittVector.constantCoeff ∘ c)
      (x := WittVector.constantCoeff ∘ x) (x' := WittVector.constantCoeff ∘ T) h0 𝓜.dl
    rw [← wittVectorEqDerivation, ← wittVectorEqDerivation] at h
    have := (mem_nilradical.1 h).isUnit_add_left_of_commute
      (hP.1.map WittVector.constantCoeff) (Commute.all _ _)
    rwa [add_sub_cancel] at this
  have hD : SharpInequalityReduction.CoeffCondition_7 (m + 1)
      ((Polynomial.C (mvPolynomialInProof_13 c x 𝓜.dl) * Polynomial.X - 1).eval (v b + η')) 0 := by
    rw [addIffWittVector]
    simp only [Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X,
      Polynomial.eval_one, map_sub, map_mul, map_one, map_zero, map_add]
    have hb' := congrArg tr hb
    simp only [map_mul, map_one] at hb'
    simp only [map_mul, map_neg, map_sub, map_add] at existsCongr
    linear_combination (tr (mvPolynomialInProof_13 c T 𝓜.dl)) * existsCongr +
      (1 - (tr (mvPolynomialInProof_13 c x 𝓜.dl) - tr (mvPolynomialInProof_13 c T 𝓜.dl)) * (tr (v b) + tr η')) * hb'
  have hValuationEqOne : IsUnit (((Polynomial.derivative
      (Polynomial.C (mvPolynomialInProof_13 c x 𝓜.dl) * Polynomial.X - 1)).eval (v b + η')).coeff 0) := by
    simpa using hValueNeZero_26
  obtain ⟨d, hd, hFinrankIdentity_4⟩ := wittVectorWittVector_2 p A (m + 1) _ _ (Nat.succ_pos m) hD hValuationEqOne
  have hd1Impl : mvPolynomialInProof_13 c x 𝓜.dl * d = 1 := by simpa [sub_eq_zero] using hd
  have hW : SharpInequalityReduction.CoeffCondition_7 (m + 1) ((𝓜.W.map (mvPolynomialInProof_13 c x)).eval (Θ + η)) 0 := by
    rw [addIffWittVector, Polynomial.eval_map, map_zero]
    change tr (evalMvPolynomial c x (Θ + η) 𝓜.W) = 0
    have hPolynomialGtAlgebraMap := congrArg tr hP.2.1
    have heImpl := congrArg tr he
    simp only [map_mul, map_one, map_zero] at hPolynomialGtAlgebraMap heImpl
    simp only [map_mul, map_neg, map_sub] at hη
    linear_combination (tr (evalMvPolynomial c T Θ (Polynomial.derivative 𝓜.W))) * hη -
      (tr (evalMvPolynomial c x (Θ + η) 𝓜.W)) * heImpl +
      (tr (v e) * tr (evalMvPolynomial c T Θ (Polynomial.derivative 𝓜.W))) * hPolynomialGtAlgebraMap +
      (tr (evalMvPolynomial c T Θ (Polynomial.derivative 𝓜.W)) * tr η) * heImpl
  have hIsUnitEqBy :
      IsUnit (((Polynomial.derivative (𝓜.W.map (mvPolynomialInProof_13 c x))).eval (Θ + η)).coeff 0) := by
    rw [Polynomial.derivative_map, Polynomial.eval_map]
    change IsUnit (WittVector.constantCoeff
      (evalMvPolynomial c x (Θ + η) (Polynomial.derivative 𝓜.W)))
    have h := evalDerivationMemI (nilradical A) (WittVector.constantCoeff ∘ c)
      (x := WittVector.constantCoeff ∘ x) (x' := WittVector.constantCoeff ∘ T) h0 hFrameIdentity_4
      (Polynomial.derivative 𝓜.W)
    rw [← elimIdentity, ← elimIdentity] at h
    have hu := IsUnit.of_mul_eq_one_right (v e) he
    have := (mem_nilradical.1 h).isUnit_add_left_of_commute (hu.map WittVector.constantCoeff)
      (Commute.all _ _)
    rwa [add_sub_cancel] at this
  obtain ⟨carrierInProof, hCarrierBound, hCarrierLift⟩ := wittVectorWittVector_2 p A (m + 1) _ _ (Nat.succ_pos m) hW hIsUnitEqBy
  rw [Polynomial.eval_map] at hCarrierBound
  refine ⟨carrierInProof, fun f => d * evalMvPolynomial c x carrierInProof (𝓜.el f),
    ⟨IsUnit.of_mul_eq_one d hd1Impl, hCarrierBound, fun f => ?_⟩, fun f => ?_⟩
  · change mvPolynomialInProof_13 c x 𝓜.dl * (d * evalMvPolynomial c x carrierInProof (𝓜.el f)) =
      evalMvPolynomial c x carrierInProof (𝓜.el f)
    rw [← mul_assoc, hd1Impl, one_mul]
  · rw [addIffWittVector] at hFinrankIdentity_4 hCarrierLift ⊢
    have hOneIdentity_13 : tr (evalMvPolynomial c x carrierInProof (𝓜.el f)) =
        tr (evalMvPolynomial c x (Θ + η) (𝓜.el f)) := by
      rw [elimIdentity, elimIdentity, hCarrierLift]
    have hinv' := congrArg tr (hinv f)
    have hPf := congrArg tr (hP.2.2 f)
    have hb' := congrArg tr hb
    simp only [map_mul, map_one] at hinv' hPf hb'
    rw [map_mul, hFinrankIdentity_4, hOneIdentity_13]
    simp only [matrixZMod, ← hx, map_mul, map_add, map_sub, map_one]
    linear_combination (-(tr (evalMvPolynomial c x (Θ + η) (𝓜.el f)) * (tr (v b) + tr η')) +
      tr (evalMvPolynomial c T Θ (𝓜.el f)) * tr (v b)) * hinv' + (-tr (v b)) * hPf +
      tr (v f) * hb'

end point

end ExplicitBounds.WittVectorMonotoneTheory
