import P.NumberFieldAbc.FixedDegreeInequality.ArithmeticFixedDegreeCondition2
import P.NumberFieldAbc.FixedDegreeInequality.WittVectorHJ
import P.NumberFieldAbc.FixedDegreeInequality.Specialise
import P.NumberFieldAbc.FixedDegreeInequality.Submodule

noncomputable section
namespace Arithmetic.FixedDegree
open MvPolynomial ArithmeticProofFramework.PrimePowerModules.WittCoordinatePolynomials Arithmetic.V Arithmetic.V.GrowthSteps
open Arithmetic.WittVectorMethod.RationalPointInProof (MatrixCoeffCarrier mvPolynomialWittVector)

namespace ArithmeticFixedDegreeCondition_41

section Eval
variable {p : ℕ} [Fact p.Prime] {K ι : Type} [Field K] {n : ℕ}

theorem aevalIdentity_11 {R R' : Type} [CommRing R] [CommRing R'] [Algebra K R] [Algebra K R']
    (φ : R →ₐ[K] R') (z : Pt p ι R) (Q : idealMvPowerSeries K fun _ : ι => n) :
    φ (ev K (fun _ : ι => n) z Q) =
      ev K (fun _ : ι => n) (fun l => WittVector.map φ.toRingHom (z l)) Q := by
  simp only [ev]
  rw [← AlgHom.comp_apply, MvPolynomial.comp_aeval]
  congr 1

omit [Fact p.Prime] in
theorem evalIdentity_5 {R : Type} [CommRing R] [Algebra K R] {z z' : Pt p ι R}
    (h : ∀ l, ∀ j < n, (z l).coeff j = (z' l).coeff j) (Q : idealMvPowerSeries K fun _ : ι => n) :
    ev K (fun _ : ι => n) z Q = ev K (fun _ : ι => n) z' Q := by
  have e : (fun v : elimInr fun _ : ι => n => (z v.1.1).coeff v.1.2) =
      fun v => (z' v.1.1).coeff v.1.2 := funext fun v => h _ _ v.2
  simp only [ev, e]
end Eval

section wittVector_129
variable {p : ℕ} [Fact p.Prime] {n : ℕ}

theorem wittVectorIffCoeff {R : Type} [CommRing R] {a b : WittVector p R} :
    WittVector.truncate n a = WittVector.truncate n b ↔ ∀ j < n, a.coeff j = b.coeff j := by
  constructor
  · intro h j hj
    have := congrArg (fun t => TruncatedWittVector.coeff ⟨j, hj⟩ t) h
    simpa [WittVector.coeff_truncate] using this
  · intro h
    ext i
    simp [WittVector.coeff_truncate, h i i.2]

theorem wittVectorIdentity_51 {R R' α : Type} [CommRing R] [CommRing R']
    (f : WittVector p R →+* WittVector p R') {z z' : α → WittVector p R'}
    (h : ∀ l, WittVector.truncate n (z l) = WittVector.truncate n (z' l))
    (P : MvPolynomial α (WittVector p R)) :
    WittVector.truncate n (eval₂ f z P) = WittVector.truncate n (eval₂ f z' P) := by
  rw [MvPolynomial.hom_eval₂, MvPolynomial.hom_eval₂]
  congr 1
  funext l
  exact h l
end wittVector_129

section Grading
variable {p : ℕ} [Fact p.Prime] {m Γ : ℕ}

omit [Fact p.Prime] in
theorem indexIdentity {κ : Type} (I J : ProjectiveVarietiesCondition fun _ : κ => m + 1) :
    index p m Γ (I + J) = index p m Γ I + index p m Γ J := by
  simp only [index, map_add]

variable (p m Γ) in
def idealInProof_12 (L : ℕ) (S κ : Type) [CommRing S] : Ideal (idealMvPowerSeries S fun _ : κ => m + 1) where
  carrier := {f | ∀ I, index p m Γ I < L → f.coeff I = 0}
  add_mem' := by
    intro f g hf hg I hI
    simp [hf I hI, hg I hI]
  zero_mem' := by
    intro I _
    simp
  smul_mem' := by
    classical
    intro c f hf I hI
    rw [smul_eq_mul, coeff_mul]
    refine Finset.sum_eq_zero fun ijImpl hij => ?_
    have hle : index p m Γ ijImpl.2 ≤ index p m Γ I := by
      rw [Finset.HasAntidiagonal.mem_antidiagonal] at hij
      rw [← hij, indexIdentity]
      omega
    rw [hf _ (lt_of_le_of_lt hle hI), mul_zero]

omit [Fact p.Prime] in
theorem coeffEqZero_42 {L : ℕ} {S κ : Type} [CommRing S] {f : idealMvPowerSeries S fun _ : κ => m + 1} :
    f ∈ idealInProof_12 p m Γ L S κ ↔ ∀ I, index p m Γ I < L → f.coeff I = 0 :=
  Iff.rfl

def submoduleInProof_137 (K R : Type) [Field K] [AddCommGroup R] [Module K R] (n : ℤ) : Submodule K R :=
  if 0 ≤ n then ⊤ else ⊥

variable {K S κ : Type} [Field K] [CommRing S] [Algebra K S]

theorem submoduleIff_22 {x : S} {n : ℤ} : x ∈ submoduleInProof_137 K S n ↔ (n < 0 → x = 0) := by
  by_cases h : 0 ≤ n
  · simp [submoduleInProof_137, h, not_lt.2 h]
  · simp [submoduleInProof_137, h, lt_of_not_ge h]

omit [Fact p.Prime] in
theorem monotoneLeSubmodule : Monotone (submoduleInProof_137 K S) ∧ (1 : S) ∈ submoduleInProof_137 K S 0 ∧
    ∀ a b, submoduleInProof_137 K S a * submoduleInProof_137 K S b ≤ submoduleInProof_137 K S (a + b) := by
  refine ⟨fun a b hab => ?_, by simp [submoduleInProof_137], fun a b => ?_⟩
  · unfold submoduleInProof_137
    split_ifs <;> first | exact le_rfl | exact le_top | exact bot_le | omega
  · unfold submoduleInProof_137
    split_ifs <;> simp_all [Submodule.bot_mul, Submodule.mul_bot]; omega

def wittVector_38 (p m Γ : ℕ) {κ : Type} (v : elimInr fun _ : κ => m + 1) : ℤ :=
  ((p ^ v.1.2 * (Γ - 2 * v.1.2) : ℕ) : ℤ)

omit [Fact p.Prime] in
theorem finsuppEqIndex_2 (I : ProjectiveVarietiesCondition fun _ : κ => m + 1) :
    Finsupp.weight (wittVector_38 p m Γ) I = (index p m Γ I : ℤ) := by
  simp only [index, wittVector_38, Finsupp.weight_apply, Finsupp.sum]
  push_cast
  rfl

variable (p m Γ K) in
def CoeffSubmoduleCondition_5 (γ : ℤ) (a : WittVector p (idealMvPowerSeries S fun _ : κ => m + 1)) : Prop :=
  ∀ j ≤ m, ∀ I, (a.coeff j).coeff I ∈
    submoduleInProof_137 K S (Finsupp.weight (wittVector_38 p m Γ) I - p ^ j * (γ - 2 * j))

theorem wittVectorGtAdd_4 (γ : ℤ) : CoeffSubmoduleCondition_5 p m Γ K γ
    (0 : WittVector p (idealMvPowerSeries S fun _ : κ => m + 1)) := by
  intro j _ I
  simp

omit [Fact p.Prime] in
theorem CoeffSubmoduleCondition_5.mono {γ γ' : ℤ} (h : γ' ≤ γ) {a : WittVector p (idealMvPowerSeries S fun _ : κ => m + 1)}
    (ha : CoeffSubmoduleCondition_5 p m Γ K γ a) : CoeffSubmoduleCondition_5 p m Γ K γ' a := by
  intro j hj I
  have := ha j hj I
  rw [submoduleIff_22] at this ⊢
  intro hn
  refine this ?_
  have : (0 : ℤ) ≤ (p : ℤ) ^ j := pow_nonneg (Int.natCast_nonneg p) j
  nlinarith

omit [Fact p.Prime] in
theorem finsuppNonneg_3 (I : ProjectiveVarietiesCondition fun _ : κ => m + 1) :
    0 ≤ Finsupp.weight (wittVector_38 p m Γ) I := by
  rw [finsuppEqIndex_2]
  exact Int.natCast_nonneg _

theorem wittVectorGtAdd_6 (s : WittVector p S) :
    CoeffSubmoduleCondition_5 p m Γ K 0 (WittVector.map (C : S →+* idealMvPowerSeries S fun _ : κ => m + 1) s) := by
  classical
  intro j _ I
  rw [WittVector.map_coeff, coeff_C, submoduleIff_22]
  intro hn
  split_ifs with hI
  · subst hI
    exfalso
    have : (0 : ℤ) ≤ (p : ℤ) ^ j := pow_nonneg (Int.natCast_nonneg p) j
    simp only [map_zero] at hn
    nlinarith
  · rfl

theorem wittVectorGtAdd_5 : CoeffSubmoduleCondition_5 p m Γ K 0 (1 : WittVector p (idealMvPowerSeries S fun _ : κ => m + 1)) := by
  simpa using wittVectorGtAdd_6 (p := p) (m := m) (Γ := Γ) (K := K) (κ := κ) (1 : WittVector p S)

omit [Fact p.Prime] in
theorem aevalIdentityGtAdd_2 (a : κ) : CoeffSubmoduleCondition_5 p m Γ K Γ (aevalIdentity p (fun _ : κ => m + 1) S a) := by
  classical
  intro j hj I
  simp only [aevalIdentity, WittVector.coeff_mk, Nat.lt_succ_of_le hj, dite_true, X, coeff_monomial]
  rw [submoduleIff_22]
  intro hn
  split_ifs with hI
  · exfalso
    subst hI
    have hw : Finsupp.weight (wittVector_38 p m Γ)
        (Finsupp.single (⟨(a, j), Nat.lt_succ_of_le hj⟩ : elimInr fun _ : κ => m + 1) 1) =
        wittVector_38 p m Γ (⟨(a, j), Nat.lt_succ_of_le hj⟩ : elimInr fun _ : κ => m + 1) := by
      rw [Finsupp.weight_apply]
      exact (Finsupp.sum_single_index (by simp)).trans (one_smul ℕ _)
    rw [hw] at hn
    simp only [wittVector_38] at hn
    have h0 : (0 : ℤ) ≤ (p : ℤ) ^ j := pow_nonneg (Int.natCast_nonneg p) j
    have h1 : (Γ : ℤ) - 2 * j ≤ ((Γ - 2 * j : ℕ) : ℤ) := by omega
    push_cast at hn
    nlinarith [mul_le_mul_of_nonneg_left h1 h0]
  · rfl
end Grading

section wittVector_132
variable {p : ℕ} [Fact p.Prime] {m Γ : ℕ} {K S κ : Type} [Field K] [CharP K p] [CommRing S]
  [Algebra K S]

theorem wittVector_87 (hSub : PhaseSurjectiveSurjectivePhaseData) :
    (∀ γ (a b : WittVector p (idealMvPowerSeries S fun _ : κ => m + 1)), CoeffSubmoduleCondition_5 p m Γ K γ a →
      CoeffSubmoduleCondition_5 p m Γ K γ b → CoeffSubmoduleCondition_5 p m Γ K γ (a + b)) ∧
    ∀ γ γ' (a b : WittVector p (idealMvPowerSeries S fun _ : κ => m + 1)), CoeffSubmoduleCondition_5 p m Γ K γ a →
      CoeffSubmoduleCondition_5 p m Γ K γ' b → CoeffSubmoduleCondition_5 p m Γ K (γ + γ') (a * b) := by
  obtain ⟨hmono, h1, hmul⟩ := monotoneLeSubmodule (K := K) (S := S)
  obtain ⟨haddImpl, hprodImpl, -⟩ := hSub p m K S κ (submoduleInProof_137 K S) (wittVector_38 p m Γ) hmono h1 hmul
  exact ⟨fun γ a b ha hb => (haddImpl γ a b ha hb).1, hprodImpl⟩

theorem sumMembership_42 (hSub : PhaseSurjectiveSurjectivePhaseData) {α : Type} (s : Finset α)
    (f : α → WittVector p (idealMvPowerSeries S fun _ : κ => m + 1)) (γ : ℤ)
    (h : ∀ i ∈ s, CoeffSubmoduleCondition_5 p m Γ K γ (f i)) : CoeffSubmoduleCondition_5 p m Γ K γ (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using wittVectorGtAdd_4 γ
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact (wittVector_87 hSub).1 _ _ _ (h a (Finset.mem_insert_self a s))
      (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

theorem sumMemProd_8 (hSub : PhaseSurjectiveSurjectivePhaseData) {α : Type} (s : Finset α)
    (f : α → WittVector p (idealMvPowerSeries S fun _ : κ => m + 1)) (γ : α → ℤ)
    (h : ∀ i ∈ s, CoeffSubmoduleCondition_5 p m Γ K (γ i) (f i)) :
    CoeffSubmoduleCondition_5 p m Γ K (∑ i ∈ s, γ i) (∏ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using wittVectorGtAdd_5 (p := p) (m := m) (Γ := Γ) (K := K) (S := S) (κ := κ)
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.prod_insert ha]
    exact (wittVector_87 hSub).2 _ _ _ _ (h a (Finset.mem_insert_self a s))
      (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

theorem succPowSucc_16 (hSub : PhaseSurjectiveSurjectivePhaseData) {γ : ℤ} {a : WittVector p (idealMvPowerSeries S fun _ : κ => m + 1)}
    (ha : CoeffSubmoduleCondition_5 p m Γ K γ a) (n : ℕ) : CoeffSubmoduleCondition_5 p m Γ K (n * γ) (a ^ n) := by
  induction n with
  | zero => simpa using wittVectorGtAdd_5 (p := p) (m := m) (Γ := Γ) (K := K) (S := S) (κ := κ)
  | succ n ih =>
    rw [pow_succ]
    have := (wittVector_87 hSub).2 _ _ _ _ ih ha
    convert this using 1
    push_cast
    ring

theorem evalWittVector_8 (hSub : PhaseSurjectiveSurjectivePhaseData) {α : Type}
    (z : α → WittVector p (idealMvPowerSeries S fun _ : κ => m + 1)) (hz : ∀ l, CoeffSubmoduleCondition_5 p m Γ K Γ (z l))
    (P : MvPolynomial α (WittVector p S)) (D : ℕ) (hP : ∀ e ∈ P.support, D ≤ e.degree) :
    CoeffSubmoduleCondition_5 p m Γ K (D * Γ) (eval₂ (WittVector.map C) z P) := by
  classical
  rw [eval₂_eq]
  refine sumMembership_42 hSub _ _ _ fun e he => ?_
  have htermImpl := (wittVector_87 hSub).2 _ _ _ _ (wittVectorGtAdd_6 (P.coeff e))
    (sumMemProd_8 hSub e.support (fun i => z i ^ e i) _ fun i _ =>
        succPowSucc_16 hSub (hz i) (e i))
  refine htermImpl.mono ?_
  have hdegImpl : (D : ℤ) ≤ ∑ i ∈ e.support, (e i : ℤ) := by
    have := hP e he
    rw [Finsupp.degree_apply] at this
    exact_mod_cast this
  rw [zero_add, ← Finset.sum_mul]
  exact mul_le_mul_of_nonneg_right hdegImpl (Int.natCast_nonneg Γ)

theorem sumMembershipWittVector (hSub : PhaseSurjectiveSurjectivePhaseData) {σ ν : Type} [Fintype κ]
    (v : Matrix (σ ⊕ ν) κ (WittVector p S)) (l : σ ⊕ ν) :
    CoeffSubmoduleCondition_5 p m Γ K Γ (wittVectorAevalIdentity_5 p m v l) := by
  refine sumMembership_42 hSub _ _ _ fun a _ => ?_
  simpa using (wittVector_87 hSub).2 _ _ _ _ (wittVectorGtAdd_6 (v l a)) (aevalIdentityGtAdd_2 a)
end wittVector_132

end ArithmeticFixedDegreeCondition_41

open ArithmeticFixedDegreeCondition_41 in
theorem wittVectorEval_4 : ArithmeticFixedDegreeCondition_41 := by
  intro _ hSub p _ m Γ θ k d K S σ ν κ η _ _ _ _ _ _ _ _ _ _ ρ Q x g v w I hΓ hk _ _ hg hI
  classical
  obtain ⟨r, hr⟩ : ∃ r : σ ⊕ ν → WittVector p (idealMvPowerSeries S fun _ : κ => m + 1), ∀ l, r l =
      eval₂ (WittVector.map C) (wittVectorAevalIdentity_5 p m v) (aeval (mvPolynomialWittVector_8 p ρ x) (g l) - X l) :=
    ⟨_, fun _ => rfl⟩
  have hgy : ∀ l, eval₂ (WittVector.map C) (evalWittVector_3 p m ρ x v) (g l) =
      wittVectorAevalIdentity_5 p m v l + r l := by
    intro l
    have e := eval₂Hom_bind₁ (WittVector.map (C : S →+* idealMvPowerSeries S fun _ : κ => m + 1))
      (wittVectorAevalIdentity_5 p m v) (mvPolynomialWittVector_8 p ρ x) (g l)
    simp only [coe_eval₂Hom, ← aeval_eq_bind₁] at e
    rw [hr, eval₂_sub, eval₂_X, e]
    show _ = _ + (eval₂ _ (evalWittVector_3 p m ρ x v) (g l) - _)
    abel
  have hRLeJ_2 : ∀ l, ∀ j < m + 1, (r l).coeff j ∈ idealInProof_12 p m Γ ((θ + 1) * p ^ m) S κ := by
    intro l j hj
    rw [coeffEqZero_42]
    intro I' hI'
    have hH := evalWittVector_8 (m := m) (Γ := Γ) (K := K) hSub (wittVectorAevalIdentity_5 p m v)
      (fun l => sumMembershipWittVector hSub v l) (aeval (mvPolynomialWittVector_8 p ρ x) (g l) - X l)
      ((θ + k + 1) * p ^ m + 1) (fun e he => (hg l).2.2.2 e he)
    have hm := hH j (Nat.lt_succ_iff.1 hj) I'
    rw [submoduleIff_22, finsuppEqIndex_2] at hm
    rw [hr]
    refine hm ?_
    have hP : 1 ≤ p ^ m := Nat.one_le_pow _ _ (Fact.out : p.Prime).pos
    have coreInProof : k ≤ k * p ^ m := Nat.le_mul_of_pos_right _ hP
    have h2 : ((θ + k + 1) * p ^ m + 1) * 2 ≤ ((θ + k + 1) * p ^ m + 1) * Γ :=
      Nat.mul_le_mul_left _ (by omega)
    have h0 := Nat.zero_le (θ * p ^ m)
    have hbig : (θ + 1) * p ^ m + 2 * m ≤ ((θ + k + 1) * p ^ m + 1) * Γ := by nlinarith
    have hjm : (j : ℤ) ≤ m := by exact_mod_cast Nat.lt_succ_iff.1 hj
    have hpj : (1 : ℤ) ≤ (p : ℤ) ^ j :=
      one_le_pow₀ (by exact_mod_cast (Fact.out : p.Prime).one_lt.le)
    have hCardEqBy_7 : (((θ + 1) * p ^ m : ℕ) : ℤ) + 2 * m ≤
        (((θ + k + 1) * p ^ m + 1 : ℕ) : ℤ) * Γ := by exact_mod_cast hbig
    have cInProof_3 : (index p m Γ I' : ℤ) < (((θ + 1) * p ^ m : ℕ) : ℤ) := by exact_mod_cast hI'
    have hD : (0 : ℤ) ≤ (((θ + k + 1) * p ^ m + 1 : ℕ) : ℤ) * Γ - 2 * j := by
      have := Int.natCast_nonneg ((θ + 1) * p ^ m)
      linarith
    nlinarith [mul_le_mul_of_nonneg_right hpj hD]
  have hB : ev S (fun _ : σ ⊕ ν => m + 1) (evalWittVector_3 p m ρ x v) (wittVectorEval_3 p m x g Q) =
      ev K (fun _ : σ ⊕ ν => m + 1) (fun l => WittVector.map C (x l) + (wittVectorAevalIdentity_5 p m v l + r l))
        Q := by
    set ψ := (ev S (fun _ : σ ⊕ ν => m + 1) (evalWittVector_3 p m ρ x v)).restrictScalars K
      with hψ
    have hMvPolynomialEqAlgebraMap : ∀ s : S, ψ (C s) = C s := fun s => by
      simp [hψ, ev, algebraMap_eq]
    have hWittVectorEqToRingHom : (WittVector.map (p := p) ψ.toRingHom).comp
        (WittVector.map (C : S →+* idealMvPowerSeries S fun _ : σ ⊕ ν => m + 1)) =
          WittVector.map (p := p) (C : S →+* idealMvPowerSeries S fun _ : κ => m + 1) := by
      ext s n
      simp [WittVector.map_coeff, hMvPolynomialEqAlgebraMap]
    rw [wittVectorEval_3, show (ev S (fun _ : σ ⊕ ν => m + 1) (evalWittVector_3 p m ρ x v))
      (ev K _ _ Q) = ψ (ev K _ _ Q) from rfl, aevalIdentity_11]
    refine evalIdentity_5 (fun l j hj => ?_) Q
    have e1 : WittVector.map ψ.toRingHom (WittVector.map C (x l)) =
        WittVector.map (p := p) (C : S →+* idealMvPowerSeries S fun _ : κ => m + 1) (x l) := by
      rw [← RingHom.comp_apply, hWittVectorEqToRingHom]
    have e2 : WittVector.truncate (m + 1) (eval₂ (WittVector.map C)
        (fun i => WittVector.map ψ.toRingHom (aevalIdentity p (fun _ : σ ⊕ ν => m + 1) S i)) (g l)) =
        WittVector.truncate (m + 1)
          (eval₂ (WittVector.map C) (evalWittVector_3 p m ρ x v) (g l)) := by
      refine wittVectorIdentity_51 _ (fun l' => ?_) _
      rw [wittVectorIffCoeff]
      intro i hi
      simp only [WittVector.map_coeff, aevalIdentity, WittVector.coeff_mk, hi, dite_true, hψ, ev,
        AlgHom.toRingHom_eq_coe, RingHom.coe_coe, AlgHom.coe_restrictScalars']
      exact aeval_X _ (⟨(l', i), hi⟩ : elimInr fun _ : σ ⊕ ν => m + 1)
    rw [← hgy l]
    refine (wittVectorIffCoeff (n := m + 1)).1 ?_ j hj
    rw [map_add, map_add, map_add, coe_eval₂Hom, MvPolynomial.hom_eval₂, hWittVectorEqToRingHom, e1, e2]
  have hD : ev K (fun _ : σ ⊕ ν => m + 1) (fun l => WittVector.map C (x l) +
      (wittVectorAevalIdentity_5 p m v l + r l)) Q - filterInProof_3 p m x v Q ∈ idealInProof_12 p m Γ
          ((θ + 1) * p ^ m) S κ := by
    rw [← Ideal.Quotient.eq, ← Ideal.Quotient.mkₐ_eq_mk K, show filterInProof_3 p m x v Q =
      ev K (fun _ : σ ⊕ ν => m + 1) (fun l => WittVector.map C (x l) + wittVectorAevalIdentity_5 p m v l) Q from rfl,
      aevalIdentity_11, aevalIdentity_11]
    refine evalIdentity_5 (fun l j hj => ?_) Q
    refine (wittVectorIffCoeff (n := m + 1)).1 ?_ j hj
    rw [← add_assoc, map_add, map_add (WittVector.truncate (m + 1))]
    have h0 : WittVector.truncate (m + 1)
        (WittVector.map (Ideal.Quotient.mkₐ K
            (idealInProof_12 p m Γ ((θ + 1) * p ^ m) S κ)).toRingHom
          (r l)) = WittVector.truncate (m + 1) 0 := by
      rw [wittVectorIffCoeff]
      intro i hi
      simp [WittVector.map_coeff, Ideal.Quotient.eq_zero_iff_mem.2 (hRLeJ_2 l i hi)]
    rw [h0, map_zero, add_zero]
  have hc := (coeffEqZero_42.1 hD) I hI
  rw [coeff_sub, sub_eq_zero] at hc
  rw [hB, hc]

end Arithmetic.FixedDegree

end

noncomputable section
namespace Arithmetic.FixedDegree
open MvPolynomial ArithmeticProofFramework.PrimePowerModules.WittCoordinatePolynomials Arithmetic.V Arithmetic.V.GrowthSteps
open Arithmetic.WittVectorMethod.RationalPointInProof (MatrixCoeffCarrier mvPolynomialWittVector)
open Arithmetic.V.UniformlyEncardCondition (submoduleInProof_17 OfEquivEquivCondition)
open Fintype (card)
open MapCoeffCoeffXTheory

private theorem sumEqFinsupp {p : ℕ} {m : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι]
    (I : ProjectiveVarietiesCondition fun _ : ι => m + 1) :
    ∑ l, mapDomainEqDegree p I l = Finsupp.weight (fun v : elimInr fun _ : ι => m + 1 => p ^ v.1.2) I := by
  simp only [mapDomainEqDegree, Finsupp.weight_apply, Finsupp.sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun v _ => ?_
  simp only [smul_eq_mul, mul_ite, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ite_true]

private theorem sumLeIndex {p : ℕ} {m Γ : ℕ} {κ : Type} [Fintype κ] [DecidableEq κ]
    (hΓ : 2 * m + 2 ≤ Γ) (I : ProjectiveVarietiesCondition fun _ : κ => m + 1) : 2 * ∑ k, mapDomainEqDegree p I k ≤ index p m Γ I := by
  rw [sumEqFinsupp, index, Finsupp.weight_apply, Finsupp.weight_apply, Finsupp.sum, Finsupp.sum,
    Finset.mul_sum]
  refine Finset.sum_le_sum fun v _ => ?_
  have hj : v.1.2 < m + 1 := v.2
  simp only [smul_eq_mul]
  have : 2 ≤ Γ - 2 * v.1.2 := by omega
  calc 2 * (I v * p ^ v.1.2) = I v * (p ^ v.1.2 * 2) := by ring
    _ ≤ I v * (p ^ v.1.2 * (Γ - 2 * v.1.2)) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ this)

theorem indexBound_2 : ArithmeticFixedDegreeCondition_32 := by
  intro hSLImpl hSub p _ m Γ θ c k K S σ ν κ η _ _ _ _ _ _ _ _ _ _ ρ x v A w I' I hΓ hk hρ hx hI
  rw [monomialEqSpecialise ρ x v A I' I]
  refine specialiseMemSubmodule ρ x v A _ _ _ fun d hd => ⟨⟨indexBound hSub hΓ ρ x v A I' I d hd,
    finsuppLeSum hSub ρ x v A I' I d hd⟩, monomialMemPow hSLImpl hSub w ρ x v A I' I d
      (by omega) hρ hx ?_⟩
  have h1 := indexBound hSub hΓ ρ x v A I' I d hd
  have h2 := finsuppLeSum hSub ρ x v A I' I d hd
  have h3 := sumLeIndex (p := p) hΓ I
  have h4 := sumLeIndex (p := p) hΓ I'
  rw [sumEqFinsupp] at h4
  have h5 := Finset.sum_compl_add_sum A (fun a => mapDomainEqDegree p I a)
  have h6Impl : (θ + 1) * p ^ m ≤ k * p ^ m := Nat.mul_le_mul_right _ (by omega)
  generalize (θ + 1) * p ^ m = B at hI h6Impl
  generalize k * p ^ m = C at h6Impl ⊢
  omega

end Arithmetic.FixedDegree

end

noncomputable section
namespace Arithmetic.FixedDegree
open MvPolynomial ArithmeticProofFramework.PrimePowerModules.WittCoordinatePolynomials Arithmetic.V Arithmetic.V.GrowthSteps
open Arithmetic.WittVectorMethod.RationalPointInProof (MatrixCoeffCarrier mvPolynomialWittVector maximalIdealIdentity)

private lemma botIdentity_33 (p : ℕ) {K : Type} [Field K] (n : ℕ) {ι κ : Type}
    {t : ℝ} {k : ℕ} (r : Pt p κ (MatrixCoeffCarrier K n ι)) (zeroLeCardDistinct : (k : ℝ) < t) :
    maximalIdealIdentity p K n t k r = ⊥ := by
  have h : (submoduleDep_3 p (fun _ : κ => n) K 1 t ⊓ submoduleDep p (fun _ : κ => n) K 1 k) = ⊥ := by
    rw [eq_bot_iff]
    intro P hP
    rw [Submodule.mem_inf] at hP
    obtain ⟨h₁, h₂⟩ := hP
    rw [submoduleDep_3, mem_restrictSupport_iff] at h₁
    rw [submoduleDep, mem_restrictSupport_iff] at h₂
    rw [Submodule.mem_bot, ← MvPolynomial.support_eq_empty, Finset.eq_empty_iff_forall_notMem]
    intro a ha
    have e₁ : t ≤ asIdealEqP p 1 a := h₁ ha
    have e₂ : asIdealEqP p 1 a ≤ k := h₂ ha
    linarith
  rw [maximalIdealIdentity, h, Submodule.map_bot]

private lemma aevalIdentityEqCoeff_5 (p : ℕ) [Fact p.Prime] (m : ℕ) {K S ι : Type}
    [Field K] [CommRing S] [Algebra K S] (x : Pt p ι S) (P : MvPolynomial ι (WittVector p K)) :
    ev K _ x ((mvPolynomialWittVector p K (aevalIdentity p (fun _ : ι => m + 1) K) P).coeff 0) =
      (mvPolynomialWittVector p K x P).coeff 0 := by
  let f : MatrixCoeffCarrier K (m + 1) ι →+* S := (ev K (fun _ : ι => m + 1) x).toRingHom
  let φ : MvPolynomial ι (WittVector p K) →+* S :=
    (WittVector.constantCoeff (p := p) (R := S)).comp
      ((WittVector.map f).comp (mvPolynomialWittVector p K (aevalIdentity p (fun _ : ι => m + 1) K)))
  let ψ : MvPolynomial ι (WittVector p K) →+* S :=
    (WittVector.constantCoeff (p := p) (R := S)).comp (mvPolynomialWittVector p K x)
  have key : φ = ψ := by
    apply MvPolynomial.ringHom_ext
    · intro a
      simp only [φ, ψ, f, RingHom.comp_apply, mvPolynomialWittVector, coe_eval₂Hom, eval₂_C,
        WittVector.constantCoeff_apply, WittVector.map_coeff]
      simp
    · intro i
      simp only [φ, ψ, f, RingHom.comp_apply, mvPolynomialWittVector, coe_eval₂Hom, eval₂_X,
        WittVector.constantCoeff_apply, WittVector.map_coeff]
      simp only [ev, AlgHom.toRingHom_eq_coe, aevalIdentity, Order.lt_add_one_iff, WittVector.coeff_mk,
        zero_le, ↓reduceDIte, RingHom.coe_coe]
      exact MvPolynomial.aeval_X _ _
  have h := congrArg (fun g => g P) key
  simpa [φ, ψ, f, WittVector.constantCoeff_apply, WittVector.map_coeff] using h

theorem hunitBotIdentity : PrimeCharPCondition_73 := by
  intro p _ m t k K S σ ν _ _ _ _ _ _ _ _ ρ Q x zeroLeCardDistinct hQ hunit
  obtain ⟨E, -, hE⟩ := hQ
  rw [botIdentity_33 p (m + 1) _ (by exact_mod_cast zeroLeCardDistinct), Submodule.bot_mul,
    Submodule.mem_bot] at hE
  have hJImpl : (mvPolynomialWittVector p K (aevalIdentity p (fun _ : σ ⊕ ν => m + 1) K) (matrixDependent ρ)).coeff 0 ≠ 0 := by
    intro h0
    have h1 := aevalIdentityEqCoeff_5 p m x (matrixDependent ρ)
    rw [h0, map_zero] at h1
    have hu := hunit.map (WittVector.constantCoeff (p := p) (R := S))
    rw [WittVector.constantCoeff_apply, ← h1] at hu
    exact not_isUnit_zero hu
  exact (mul_eq_zero.mp hE).resolve_left (pow_ne_zero _ hJImpl)

end Arithmetic.FixedDegree

end
