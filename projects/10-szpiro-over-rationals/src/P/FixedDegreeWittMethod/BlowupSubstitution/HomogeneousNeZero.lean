module
public import P.FixedDegreeWittMethod.BlowupSubstitution.Specialises

@[expose] public section

noncomputable section
namespace Arithmetic.WittVectorMethod.NumberFieldSide
open Arithmetic.WittVectorMethod.Core Arithmetic.WittVectorMethod.ArithmeticCondition_3 MvPolynomial
namespace CharZeroMvPolynomialCondition_30

section Multivariate
variable {γ ι : Type} [Fintype ι] [DecidableEq ι] {b : ℕ}

def kindInProof (γ : Type) (a : ι → Fin (b + 1)) : γ ⊕ ι →₀ ℕ := ∑ i, Finsupp.single (.inr i) (a i : ℕ)

omit [DecidableEq ι] in
theorem inrIdentity_74 (a : ι → Fin (b + 1)) (j : ι) : kindInProof γ a (.inr j) = a j := by
  classical
  simp [kindInProof, Finsupp.single_apply]

omit [DecidableEq ι] in
theorem monomialEqInr (a : ι → Fin (b + 1)) :
    (monomial (kindInProof γ a) 1 : MvPolynomial (γ ⊕ ι) ℤ) = ∏ i, X (.inr i) ^ (a i : ℕ) := by
  rw [kindInProof, monomial_sum_one]
  exact Finset.prod_congr rfl fun i _ => X_pow_eq_monomial.symm

def polynomialMvPolynomial_28 (e : (ι → Fin (b + 1)) → γ) : MvPolynomial (γ ⊕ ι) ℤ :=
  ∑ a, X (.inl (e a)) * ∏ i, X (.inr i) ^ (a i : ℕ)

theorem supportCoeffLeCard_6 {σ α : Type} [Fintype α] (m : α → σ →₀ ℕ) :
    supportCoeff (∑ a, monomial (m a) (1 : ℤ)) ≤ Fintype.card α := by
  classical
  calc supportCoeff (∑ a, monomial (m a) (1 : ℤ))
      = ∑ v ∈ (∑ a, monomial (m a) (1 : ℤ)).support, ∑ a, if m a = v then 1 else 0 := by
        refine Finset.sum_congr rfl fun v _ => ?_
        rw [coeff_sum]
        simp [coeff_monomial]
    _ = ∑ a, ∑ v ∈ (∑ a, monomial (m a) (1 : ℤ)).support, if m a = v then 1 else 0 := Finset.sum_comm
    _ ≤ ∑ _a : α, 1 := Finset.sum_le_sum fun a _ => by
        rw [Finset.sum_ite_eq]
        split_ifs <;> omega
    _ = Fintype.card α := by simp

theorem boundedDegree_114 {n : ℕ} (hn : Fintype.card ι ≤ n) (e : (ι → Fin (b + 1)) → γ) :
    Bounded (n * b + 1) (polynomialMvPolynomial_28 e) := by
  constructor
  · refine totalDegree_finsetSum_le fun a _ => (totalDegree_mul _ _).trans ?_
    have h : (∏ i, X (.inr i) ^ (a i : ℕ) : MvPolynomial (γ ⊕ ι) ℤ).totalDegree ≤ n * b := by
      refine (totalDegree_finsetProd _ _).trans ((Finset.sum_le_card_nsmul _ _ b fun i _ => ?_).trans ?_)
      · rw [totalDegree_X_pow]
        exact Nat.lt_succ_iff.1 (a i).2
      · rw [smul_eq_mul]
        exact Nat.mul_le_mul_right b hn
    rw [totalDegree_X]
    omega
  · have h : polynomialMvPolynomial_28 e = ∑ a, monomial (Finsupp.single (.inl (e a)) 1 + kindInProof γ a) (1 : ℤ) :=
      Finset.sum_congr rfl fun a _ => by rw [monomial_single_add, pow_one, monomialEqInr]
    rw [h]
    refine (supportCoeffLeCard_6 _).trans ?_
    rw [Fintype.card_fun, Fintype.card_fin]
    calc (b + 1) ^ Fintype.card ι ≤ (2 ^ b) ^ n :=
          (Nat.pow_le_pow_left (Nat.succ_le_of_lt (Nat.lt_two_pow_self (n := b))) _).trans
            (Nat.pow_le_pow_right (Nat.two_pow_pos b) hn)
      _ ≤ 2 ^ (n * b + 1) := by
          rw [← pow_mul, mul_comm]
          exact Nat.pow_le_pow_right two_pos (Nat.le_succ _)

theorem specialiseEqP (e : (ι → Fin (b + 1)) → γ) {c : γ → ℤ} {P : MvPolynomial (Empty ⊕ ι) ℤ}
    (hP : P.totalDegree ≤ b) (hc : ∀ a, c (e a) = P.coeff (kindInProof Empty a)) :
    specialiseImpl c (polynomialMvPolynomial_28 e) = P := by
  classical
  have inj : Function.Injective (kindInProof Empty : (ι → Fin (b + 1)) → _) := fun a a' h =>
    funext fun j => Fin.ext (by rw [← inrIdentity_74 (γ := Empty) a j, h, inrIdentity_74])
  have sub : P.support ⊆ Finset.univ.image (kindInProof Empty : (ι → Fin (b + 1)) → _) := fun v hvImpl => by
    refine Finset.mem_image.2 ⟨fun j => ⟨v (.inr j), Nat.lt_succ_of_le
      (((monomial_le_degreeOf _ hvImpl).trans (degreeOf_le_totalDegree _ _)).trans hP)⟩, Finset.mem_univ _, ?_⟩
    ext (x | j)
    · exact x.elim
    · exact inrIdentity_74 _ j
  calc specialiseImpl c (polynomialMvPolynomial_28 e)
      = ∑ a : ι → Fin (b + 1), monomial (kindInProof Empty a) (P.coeff (kindInProof Empty a)) := by
        rw [polynomialMvPolynomial_28, map_sum]
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [← hc, ← mul_one (c (e a)), ← C_mul_monomial, monomialEqInr]
        simp [specialiseImpl]
    _ = ∑ v ∈ Finset.univ.image (kindInProof Empty : (ι → Fin (b + 1)) → _), monomial v (P.coeff v) :=
        (Finset.sum_image (f := fun v => monomial v (P.coeff v)) inj.injOn).symm
    _ = ∑ v ∈ P.support, monomial v (P.coeff v) :=
        (Finset.sum_subset sub fun v _ hvImpl => by rw [notMem_support_iff.1 hvImpl, map_zero]).symm
    _ = P := support_sum_monomial_coeff P

end Multivariate

theorem coeffLeSupport {σ : Type} {X b : ℕ} {P : MvPolynomial σ ℤ} (h : MatrixDerivationCondition X b P) (v : σ →₀ ℕ) :
    (P.coeff v).natAbs ≤ X ^ b := by
  by_cases hvImpl : v ∈ P.support
  · exact (Finset.single_le_sum (f := fun a => (P.coeff a).natAbs) (fun _ _ => Nat.zero_le _) hvImpl).trans h.2
  · rw [notMem_support_iff.1 hvImpl]
    exact Nat.zero_le _

section Univariate
variable {R S : Type} [CommRing R] [CommRing S]

def matrixInProof_168 (g : ℕ → R) (n : ℕ) : Polynomial R := ∑ k ∈ Finset.range n, Polynomial.C (g k) * Polynomial.X ^ k

theorem matrixEqCoeff (g : ℕ → R) (n k : ℕ) : (matrixInProof_168 g n).coeff k = if k < n then g k else 0 := by
  simp only [matrixInProof_168, Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul_X_pow, Finset.sum_ite_eq, Finset.mem_range]

theorem polynomialMatrix_2 (g : ℕ → R) (n : ℕ) : (Polynomial.X ^ n + matrixInProof_168 g n).Monic :=
  Polynomial.monic_X_pow_add ((Polynomial.degree_lt_iff_coeff_zero _ _).2 fun m hm => by
    rw [matrixEqCoeff, if_neg (not_lt.2 hm)])

theorem matrixIdentity_1020 (f : R →+* S) {g : ℕ → R} {g' : ℕ → S} {n : ℕ} (h : ∀ k < n, f (g k) = g' k) :
    (matrixInProof_168 g n).map f = matrixInProof_168 g' n := by
  ext k
  rw [Polynomial.coeff_map, matrixEqCoeff, matrixEqCoeff]
  split_ifs with hk
  · exact h k hk
  · exact map_zero f

variable {σ : Type} {g : ℕ → MvPolynomial σ ℤ} {n m : ℕ}

theorem matrixInProof_925 (hg : ∀ k, Bounded m (g k)) (h : n ≤ m) : NatDegreeBoundedDegreeCondition m (matrixInProof_168 g (n + 1)) := by
  refine ⟨Polynomial.natDegree_le_iff_coeff_eq_zero.2 fun k hk => ?_, fun k => ?_⟩
  · rw [matrixEqCoeff, if_neg (by omega)]
  · rw [matrixEqCoeff]
    split_ifs
    · exact hg k
    · exact ⟨by simp, by simp⟩

theorem polynomialMatrix_3 (hg : ∀ k, Bounded m (g k)) (h : n ≤ m) :
    NatDegreeBoundedDegreeCondition m (Polynomial.X ^ n + matrixInProof_168 g n) := by
  have e : Polynomial.X ^ n + matrixInProof_168 g n = matrixInProof_168 (fun k => if k < n then g k else 1) (n + 1) := by
    ext1 k
    rw [Polynomial.coeff_add, Polynomial.coeff_X_pow, matrixEqCoeff, matrixEqCoeff]
    split_ifs <;> first | omega | simp
  rw [e]
  refine matrixInProof_925 (fun k => ?_) h
  change Bounded m (if k < n then g k else 1)
  split_ifs
  · exact hg k
  · have one : supportCoeff (∑ _a : Unit, monomial (0 : σ →₀ ℕ) (1 : ℤ)) ≤ Fintype.card Unit :=
      supportCoeffLeCard_6 fun _ => 0
    rw [Fintype.sum_unique, Fintype.card_unit, ← C_apply, C_1] at one
    exact ⟨by simp, one.trans Nat.one_le_two_pow⟩

end Univariate

structure DepTauCardDepData (Φ B : Type) (s b : ℕ) where
  inv : Φ → Φ
  fr : B → Fin s → Φ
  root : B
  par : B → B
  pos : B → Fin s
  u : B → Φ
  u' : B → Φ
  primrecGtUnpair_2 : B → Φ
  rk : B → Fin (s + 1)
  finiteIndexInProof_5 : Fin (b + 1)
  finiteIndexInProof_13 : Φ → Fin (b + 1)
  finiteDimensionalLePow : (rk root : ℕ) = 0
  step : ∀ β ≠ root, (rk (par β) : ℕ) < rk β ∧ ∀ i ≠ pos β, fr (par β) i = fr β i

variable {Φ B : Type} {s b : ℕ}

theorem ofInjectiveRoot [Finite Φ] [Finite B] : Finite (DepTauCardDepData Φ B s b) := by
  refine Finite.of_injective
    (fun σ => (σ.inv, σ.fr, σ.root, σ.par, σ.pos, σ.u, σ.u', σ.primrecGtUnpair_2, σ.rk, σ.finiteIndexInProof_5, σ.finiteIndexInProof_13)) ?_
  rintro ⟨_, _, _, _, _, _, _, _, _, _, _, _, _⟩ ⟨_, _, _, _, _, _, _, _, _, _, _, _, _⟩ e
  simp only [Prod.mk.injEq] at e
  obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ := e
  rfl

def mvPolynomialInProof_619 (B : Type) (s b : ℕ) (j : Bool ⊕ Φ × Bool) (k : ℕ) : MvPolynomial (ArithmeticHyperbolicCarrier Φ B s b ⊕ Fin s) ℤ :=
  polynomialMvPolynomial_28 fun a => .inl (j, ⟨k % (b + 1), Nat.mod_lt k b.succ_pos⟩, a)

def DepTauCardDepData.cardIdentity (σ : DepTauCardDepData Φ B s b) : ModelInProof (ArithmeticHyperbolicCarrier Φ B s b) s Φ B where
  dl := mvPolynomialInProof_619 B s b (.inl false) 0
  W := Polynomial.X ^ (σ.finiteIndexInProof_5 : ℕ) + matrixInProof_168 (mvPolynomialInProof_619 B s b (.inl true)) σ.finiteIndexInProof_5
  el f := matrixInProof_168 (mvPolynomialInProof_619 B s b (.inr (f, false))) (b + 1)
  mp f := Polynomial.X ^ (σ.finiteIndexInProof_13 f : ℕ) + matrixInProof_168 (mvPolynomialInProof_619 B s b (.inr (f, true))) (σ.finiteIndexInProof_13 f)
  inv := σ.inv
  fr := σ.fr
  root := σ.root
  par := σ.par
  rk β := σ.rk β
  pos := σ.pos
  P β := polynomialMvPolynomial_28 fun a => .inr (β, a)
  u := σ.u
  u' := σ.u'
  primrecGtUnpair_2 := σ.primrecGtUnpair_2
  monic := ⟨polynomialMatrix_2 _ _, fun _ => polynomialMatrix_2 _ _⟩
  finrankBound_2 β := Nat.lt_succ_iff.1 (σ.rk β).2
  finiteDimensionalLePow := σ.finiteDimensionalLePow
  step := σ.step

theorem DepTauCardDepData.cardIdentity_170 (σ : DepTauCardDepData Φ B s b) : CardBoundedDegreeCondition ((s + 1) * b + 1) σ.cardIdentity := by
  have coeff : ∀ j k, Bounded ((s + 1) * b + 1) (mvPolynomialInProof_619 (Φ := Φ) B s b j k) := fun j k =>
    boundedDegree_114 (by simp) _
  have hb : b ≤ (s + 1) * b + 1 := (Nat.le_mul_of_pos_left b s.succ_pos).trans (Nat.le_succ _)
  exact ⟨coeff _ _, polynomialMatrix_3 (coeff _) ((Nat.lt_succ_iff.1 σ.finiteIndexInProof_5.2).trans hb),
    fun _ => matrixInProof_925 (coeff _) hb,
    fun f => polynomialMatrix_3 (coeff _) ((Nat.lt_succ_iff.1 (σ.finiteIndexInProof_13 f).2).trans hb),
    fun _ => boundedDegree_114 (by simp) _⟩

def polynomialMvPolynomial_10 (𝓜 : ModelInProof Empty s Φ B) : Bool ⊕ Φ × Bool → Polynomial (MvPolynomial (Empty ⊕ Fin s) ℤ)
  | .inl false => Polynomial.C 𝓜.dl
  | .inl true => 𝓜.W
  | .inr (f, false) => 𝓜.el f
  | .inr (f, true) => 𝓜.mp f

def depthBoundDepth (b : ℕ) (𝓜 : ModelInProof Empty s Φ B) : ArithmeticHyperbolicCarrier Φ B s b → ℤ :=
  Sum.elim (fun q => ((polynomialMvPolynomial_10 𝓜 q.1).coeff q.2.1).coeff (kindInProof Empty q.2.2))
    fun q => (𝓜.P q.1).coeff (kindInProof Empty q.2)

variable {X : ℕ} {𝓜 : ModelInProof Empty s Φ B}

theorem coeffInProof_45 (h : ArithmeticSubmoduleMatrixCondition_8 X b 𝓜) (j : Bool ⊕ Φ × Bool) (k : ℕ) : MatrixDerivationCondition X b ((polynomialMvPolynomial_10 𝓜 j).coeff k) := by
  rcases j with (_ | _) | ⟨f, _ | _⟩
  · rw [polynomialMvPolynomial_10, Polynomial.coeff_C]
    split_ifs
    · exact h.1
    · exact ⟨by simp, by simp [supportCoeff]⟩
  · exact h.2.1.2 k
  · exact (h.2.2.1 f).1.2 k
  · exact (h.2.2.1 f).2.2 k

theorem specialiseEqCoeff (h : ArithmeticSubmoduleMatrixCondition_8 X b 𝓜) (j : Bool ⊕ Φ × Bool) {k : ℕ} (hk : k < b + 1) :
    specialiseImpl (depthBoundDepth b 𝓜) (mvPolynomialInProof_619 B s b j k) = (polynomialMvPolynomial_10 𝓜 j).coeff k :=
  specialiseEqP _ (coeffInProof_45 h j k).1 fun a => by
    simp only [depthBoundDepth, Sum.elim_inl, Nat.mod_eq_of_lt hk]

theorem polynomialIdentity_207 (h : ArithmeticSubmoduleMatrixCondition_8 X b 𝓜) (j : Bool ⊕ Φ × Bool) (hm : (polynomialMvPolynomial_10 𝓜 j).Monic)
    (hd : (polynomialMvPolynomial_10 𝓜 j).natDegree ≤ b) :
    (Polynomial.X ^ (polynomialMvPolynomial_10 𝓜 j).natDegree + matrixInProof_168 (mvPolynomialInProof_619 B s b j) (polynomialMvPolynomial_10 𝓜 j).natDegree).map
      (specialiseImpl (depthBoundDepth b 𝓜)) = polynomialMvPolynomial_10 𝓜 j := by
  rw [Polynomial.map_add, Polynomial.map_pow, Polynomial.map_X,
    matrixIdentity_1020 _ (g := mvPolynomialInProof_619 B s b j) (g' := fun k => (polynomialMvPolynomial_10 𝓜 j).coeff k) (n := (polynomialMvPolynomial_10 𝓜 j).natDegree)
      fun k hk => specialiseEqCoeff h j (hk.trans (Nat.lt_succ_of_le hd))]
  exact hm.as_sum.symm

def homogeneousNeZero (h : ArithmeticSubmoduleMatrixCondition_8 X b 𝓜) : DepTauCardDepData Φ B s b where
  inv := 𝓜.inv
  fr := 𝓜.fr
  root := 𝓜.root
  par := 𝓜.par
  pos := 𝓜.pos
  u := 𝓜.u
  u' := 𝓜.u'
  primrecGtUnpair_2 := 𝓜.primrecGtUnpair_2
  rk β := ⟨𝓜.rk β, Nat.lt_succ_of_le (𝓜.finrankBound_2 β)⟩
  finiteIndexInProof_5 := ⟨𝓜.W.natDegree, Nat.lt_succ_of_le h.2.1.1⟩
  finiteIndexInProof_13 f := ⟨(𝓜.mp f).natDegree, Nat.lt_succ_of_le (h.2.2.1 f).2.1⟩
  finiteDimensionalLePow := 𝓜.finiteDimensionalLePow
  step := 𝓜.step

theorem specialisesCardIdentity (h : ArithmeticSubmoduleMatrixCondition_8 X b 𝓜) : SpecialisesImpl (homogeneousNeZero h).cardIdentity (depthBoundDepth b 𝓜) 𝓜 where
  tree := ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  poly := ⟨(specialiseEqCoeff h (.inl false) b.succ_pos).trans Polynomial.coeff_C_zero,
    polynomialIdentity_207 h (.inl true) 𝓜.monic.1 h.2.1.1,
    fun f => ⟨(matrixIdentity_1020 _ (g := mvPolynomialInProof_619 B s b (.inr (f, false))) (g' := fun k => (𝓜.el f).coeff k)
        fun _ hk => specialiseEqCoeff h (.inr (f, false)) hk).trans
        (Polynomial.as_sum_range_C_mul_X_pow' (𝓜.el f) (Nat.lt_succ_of_le (h.2.2.1 f).1.1)).symm,
      polynomialIdentity_207 h (.inr (f, true)) (𝓜.monic.2 f) (h.2.2.1 f).2.1⟩,
    fun β => specialiseEqP _ (h.2.2.2 β).1 fun _ => rfl⟩

end CharZeroMvPolynomialCondition_30
open CharZeroMvPolynomialCondition_30

theorem haveIRange : ModelEmptyCondition_2 := by
  intro Φ B _ _ s b
  haveI := ofInjectiveRoot (Φ := Φ) (B := B) (s := s) (b := b)
  refine ⟨Set.range DepTauCardDepData.cardIdentity, Set.finite_range _, ?_, fun X 𝓜 h =>
    ⟨_, ⟨homogeneousNeZero h, rfl⟩, depthBoundDepth b 𝓜, specialisesCardIdentity h, ?_⟩⟩
  · rintro _ ⟨σ, rfl⟩
    exact σ.cardIdentity_170
  · rintro (q | q)
    · exact coeffLeSupport (coeffInProof_45 h q.1 q.2.1) _
    · exact coeffLeSupport (h.2.2.2 q.1) _

end Arithmetic.WittVectorMethod.NumberFieldSide
