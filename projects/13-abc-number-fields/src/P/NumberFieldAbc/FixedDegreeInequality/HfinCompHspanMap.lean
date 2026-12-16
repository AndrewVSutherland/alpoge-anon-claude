import P.NumberFieldAbc.FixedDegreeInequality.Index2
import P.NumberFieldAbc.FixedDegreeInequality.MulLeMax
import P.NumberFieldAbc.FixedDegreeInequality.ArithmeticFixedDegreeCondition2

noncomputable section
namespace Arithmetic.FixedDegree
open MvPolynomial ArithmeticProofFramework.PrimePowerModules.WittCoordinatePolynomials Arithmetic.V Arithmetic.V.GrowthSteps
open Arithmetic.WittVectorMethod.RationalPointInProof (MatrixCoeffCarrier)

namespace ArithmeticFixedDegreeCondition_9

section rowInProof_11
variable {p : ℕ} [Fact p.Prime] {m : ℕ}

private def InsertUnionCondition {R : Type} [CommRing R] (m : ℕ) (x y : WittVector p R) : Prop :=
  WittVector.truncate (m + 1) x = WittVector.truncate (m + 1) y

private theorem coeffIff_11 {R : Type} [CommRing R] {x y : WittVector p R} :
    InsertUnionCondition m x y ↔ ∀ j ≤ m, x.coeff j = y.coeff j := by
  constructor
  · intro h j hj
    have := congrArg (fun t => t.coeff (⟨j, by omega⟩ : Fin (m + 1))) h
    simpa [WittVector.coeff_truncate] using this
  · intro h
    exact TruncatedWittVector.ext fun i => by
      rw [WittVector.coeff_truncate, WittVector.coeff_truncate, h i (by omega)]

private theorem InsertUnionCondition.trans {R : Type} [CommRing R] {x y z : WittVector p R} (h : InsertUnionCondition m x y)
    (h' : InsertUnionCondition m y z) : InsertUnionCondition m x z := Eq.trans h h'

private theorem InsertUnionCondition.add {R : Type} [CommRing R] {x y x' y' : WittVector p R} (h : InsertUnionCondition m x x')
    (h' : InsertUnionCondition m y y') : InsertUnionCondition m (x + y) (x' + y') := by
  unfold InsertUnionCondition at *
  rw [map_add, map_add, h, h']

private theorem InsertUnionCondition.mul {R : Type} [CommRing R] {x y x' y' : WittVector p R} (h : InsertUnionCondition m x x')
    (h' : InsertUnionCondition m y y') : InsertUnionCondition m (x * y) (x' * y') := by
  unfold InsertUnionCondition at *
  rw [map_mul, map_mul, h, h']

private theorem InsertUnionCondition.mprInProof {R α : Type} [CommRing R] (s : Finset α) {f g : α → WittVector p R}
    (h : ∀ a, InsertUnionCondition m (f a) (g a)) : InsertUnionCondition m (∑ a ∈ s, f a) (∑ a ∈ s, g a) := by
  unfold InsertUnionCondition at *
  rw [map_sum, map_sum]
  exact Finset.sum_congr rfl fun a _ => h a

omit [Fact p.Prime] in
private theorem addIdentity_622 {α : Type} {j : ℕ} (h : j ≤ m) (f : j < m + 1 → α) (g : α) :
    (if h' : j < m + 1 then f h' else g) = f (by omega) := by
  simp [show j < m + 1 by omega]

omit [Fact p.Prime] in
private theorem aevalIdentityEqZero {ι R : Type} [CommRing R] (l : ι) (j : ℕ) :
    (aevalIdentity p (fun _ : ι => m + 1) R l).coeff j =
      if h : j < m + 1 then X (R := R) (σ := elimInr fun _ : ι => m + 1) ⟨(l, j), h⟩ else 0 := by
  simp only [aevalIdentity, WittVector.coeff_mk]

private theorem wittVectorGtToRingHom_3 {ι R T : Type} [CommRing R] [CommRing T] [Algebra R T]
    (η : Pt p ι T) (l : ι) :
    InsertUnionCondition m (WittVector.map (ev R (fun _ : ι => m + 1) η).toRingHom (aevalIdentity p _ R l)) (η l) := by
  rw [coeffIff_11]
  intro j hj
  rw [WittVector.map_coeff, aevalIdentityEqZero, addIdentity_622 hj]
  exact aeval_X _ _

private theorem coeffIffLtSuccIffEq {ι A R : Type} [CommRing R] [CommRing A] [Algebra R A]
    {z z' : Pt p ι A} (h : ∀ l, InsertUnionCondition m (z l) (z' l)) (Q : idealMvPowerSeries R fun _ : ι => m + 1) :
    ev R _ z Q = ev R _ z' Q := by
  simp only [ev]
  congr 1
  congr 1
  funext v
  exact coeffIff_11.1 (h v.1.1) v.1.2 (Nat.lt_succ_iff.1 v.2)

private theorem depEqEval {ι K A B : Type} [CommRing K] [CommRing A] [CommRing B] [Algebra K A]
    [Algebra K B] (f : A →ₐ[K] B) (z : Pt p ι A) (Q : idealMvPowerSeries K fun _ : ι => m + 1) :
    f (ev K _ z Q) = ev K _ (fun l => WittVector.map (f : A →+* B) (z l)) Q := by
  simp only [ev, comp_aeval_apply, WittVector.map_coeff]
  rfl

omit [Fact p.Prime] in
private theorem coeffEqSupport_3 {ι μ S : Type} [CommRing S]
    (η : Pt p ι (idealMvPowerSeries S fun _ : μ => m + 1)) (P : idealMvPowerSeries S fun _ : ι => m + 1)
    (I : ProjectiveVarietiesCondition fun _ : μ => m + 1) :
    (ev S _ η P).coeff I =
      ∑ I' ∈ P.support, P.coeff I' * (ev S _ η (monomial I' 1)).coeff I := by
  conv_lhs => rw [P.as_sum]
  rw [map_sum, coeff_sum]
  refine Finset.sum_congr rfl fun I' _ => ?_
  rw [show monomial I' (P.coeff I') = C (P.coeff I') * monomial I' 1 by
    rw [C_mul_monomial, mul_one], map_mul]
  simp only [ev, aeval_C, algebraMap_eq, coeff_C_mul]

end rowInProof_11

section TruncCarrier
variable (p : ℕ) [Fact p.Prime] (m : ℕ) {κ μ : Type} [Fintype μ]

private def row {S : Type} [CommRing S] (a : Matrix κ μ (WittVector p S)) (i : κ) :
    WittVector p (idealMvPowerSeries S fun _ : μ => m + 1) :=
  ∑ k, WittVector.map C (a i k) * aevalIdentity p (fun _ : μ => m + 1) S k

variable (K : Type) [Field K] (κ μ) in
private def change (I' : ProjectiveVarietiesCondition fun _ : κ => m + 1) (I : ProjectiveVarietiesCondition fun _ : μ => m + 1) :
    MatrixCoeffCarrier K (m + 1) (κ × μ) :=
  (ev K _ (row p m (Matrix.of fun i k => aevalIdentity p (fun _ : κ × μ => m + 1) K (i, k)))
    (monomial I' 1)).coeff I

variable {p m}

private theorem rowIdentity_7 {K S : Type} [Field K] [CommRing S] [Algebra K S]
    (a : Matrix κ μ (WittVector p S)) (I' : ProjectiveVarietiesCondition fun _ : κ => m + 1) (I : ProjectiveVarietiesCondition fun _ : μ => m + 1) :
    ev K _ (fun q : κ × μ => a q.1 q.2) (change p m κ μ K I' I) =
      (ev S _ (row p m a) (monomial I' 1)).coeff I := by
  set e := ev K _ (fun q : κ × μ => a q.1 q.2)
  set P := ev K (fun _ : κ => m + 1)
    (row p m (Matrix.of fun i k => aevalIdentity p (fun _ : κ × μ => m + 1) K (i, k))) (monomial I' 1)
  have hc : ((mapAlgHom e) P).coeff I = e (P.coeff I) := by
    rw [mapAlgHom_apply, coeff_map]
    rfl
  have h := depEqEval (m := m) (mapAlgHom e)
    (row p m (Matrix.of fun i k => aevalIdentity p (fun _ : κ × μ => m + 1) K (i, k))) (monomial I' 1)
  rw [change, ← hc, h]
  have h2 : ev K (fun _ : κ => m + 1) (row p m a) (monomial I' 1) =
      ev S (fun _ : κ => m + 1) (row p m a) (monomial I' 1) := by
    simp only [ev, aeval_monomial, map_one, one_mul]
  rw [← h2]
  refine congrArg (fun P : idealMvPowerSeries S fun _ : μ => m + 1 => P.coeff I) (coeffIffLtSuccIffEq (fun i => ?_) _)
  simp only [row, map_sum, map_mul]
  refine InsertUnionCondition.mprInProof _ fun k => InsertUnionCondition.mul ?_ ?_
  · rw [coeffIff_11]
    intro j hj
    simp only [WittVector.map_coeff, Matrix.of_apply]
    rw [aevalIdentityEqZero, addIdentity_622 hj]
    simp only [mapAlgHom_apply, map_C, RingHom.coe_coe]
    exact congrArg C (aeval_X _ _)
  · rw [coeffIff_11]
    intro j hj
    simp only [WittVector.map_coeff]
    rw [aevalIdentityEqZero, aevalIdentityEqZero, addIdentity_622 hj, addIdentity_622 hj]
    exact map_X (e : (idealMvPowerSeries K fun _ : κ × μ => m + 1) →+* S) _

private theorem filterEqAeval {K S ι : Type} [Field K] [CommRing S] [Algebra K S] [Fintype κ]
    (x : Pt p ι S) (ν : Matrix ι κ (WittVector p S)) (a : Matrix κ μ (WittVector p S))
    (Q : MatrixCoeffCarrier K (m + 1) ι) :
    filterInProof_3 p m x (ν * a) Q = ev S _ (row p m a) (filterInProof_3 p m x ν Q) := by
  rw [filterInProof_3, filterInProof_3, ← AlgHom.restrictScalars_apply K (ev S _ (row p m a)), depEqEval]
  symm
  apply coeffIffLtSuccIffEq
  intro l
  simp only [map_add, map_sum, map_mul]
  refine InsertUnionCondition.trans (y := WittVector.map C (x l) + ∑ k, WittVector.map C (ν l k) * row p m a k)
    (InsertUnionCondition.add ?_ (InsertUnionCondition.mprInProof _ fun k => InsertUnionCondition.mul ?_ ?_)) ?_
  · rw [coeffIff_11]; intro j _; simp [WittVector.map_coeff, ev]
  · rw [coeffIff_11]; intro j _; simp [WittVector.map_coeff, ev]
  · exact wittVectorGtToRingHom_3 (row p m a) k
  · rw [show WittVector.map C (x l) + ∑ k, WittVector.map C (ν l k) * row p m a k =
        WittVector.map C (x l) + ∑ k', WittVector.map C ((ν * a) l k') *
          aevalIdentity p (fun _ : μ => m + 1) S k' by
      simp only [row, Matrix.mul_apply, map_sum, map_mul, Finset.mul_sum, Finset.sum_mul, mul_assoc]
      rw [Finset.sum_comm]]
    rfl

private theorem filterEqRow {K S : Type} [Field K] [CommRing S] [Algebra K S]
    (x : Pt p κ S) (a : Matrix κ μ (WittVector p S)) (Q : MatrixCoeffCarrier K (m + 1) κ) :
    filterInProof_3 p m x a Q = ev S _ (row p m a) (shift p m x Q) := by
  rw [filterInProof_3, shift, ← AlgHom.restrictScalars_apply K (ev S _ (row p m a)), depEqEval]
  symm
  apply coeffIffLtSuccIffEq
  intro l
  simp only [Pi.add_apply, Pt.map, map_add]
  refine InsertUnionCondition.add ?_ ?_
  · rw [coeffIff_11]; intro j _; simp [WittVector.map_coeff, ev]
  · exact wittVectorGtToRingHom_3 (row p m a) l

end TruncCarrier

section rowInProof_12
variable {p : ℕ} [Fact p.Prime] {m : ℕ}

private def indicatorIdentity {σ K : Type} [Field K] (w : σ → ℤ) (n : ℤ) : Submodule K (MvPolynomial σ K) :=
  restrictSupport K {b | Finsupp.weight w b ≤ n}

private theorem monotoneIndicatorIdentity {σ K : Type} [Field K] (w : σ → ℤ) : Monotone (indicatorIdentity (K := K) w) :=
  fun _ _ h => by
    apply restrictSupport_mono
    exact fun _ hb => le_trans hb h

private theorem mvPolynomialMemIndicatorIdentity {σ K : Type} [Field K] (w : σ → ℤ) :
    (1 : MvPolynomial σ K) ∈ indicatorIdentity w 0 := by
  rw [indicatorIdentity, mem_restrictSupport_iff]
  intro b hb
  rw [Finset.mem_coe, support_one, Finset.mem_singleton] at hb
  subst hb
  simp

private theorem indicatorIdentity_22 {σ K : Type} [Field K] (w : σ → ℤ) (a c : ℤ) :
    indicatorIdentity (K := K) w a * indicatorIdentity w c ≤ indicatorIdentity w (a + c) := by
  classical
  refine Submodule.mul_le.2 fun x hx y hy => ?_
  rw [indicatorIdentity, mem_restrictSupport_iff] at *
  intro b hb
  obtain ⟨u, hu, v, hvImpl, rfl⟩ := Finset.mem_add.1 (support_mul x y hb)
  simp only [Set.mem_ofPred_eq, map_add]
  exact add_le_add (hx hu) (hy hvImpl)

private theorem mvPolynomialMemIndicatorIdentity_2 {σ K : Type} [Field K] (w : σ → ℤ) {n : ℤ} (s : σ) (h : w s ≤ n) :
    (X s : MvPolynomial σ K) ∈ indicatorIdentity w n := by
  rw [indicatorIdentity, mem_restrictSupport_iff, support_X]
  intro b hb
  rw [Finset.coe_singleton, Set.mem_singleton_iff] at hb
  subst hb
  simpa [Finsupp.weight_single] using h

private def IsLocalRingIdealCondition {K S μ : Type} [Field K] [CommRing S] [Algebra K S] (Φ : ℤ → Submodule K S)
    (ω : (elimInr fun _ : μ => m + 1) → ℤ) (γ : ℤ) (a : WittVector p (idealMvPowerSeries S fun _ : μ => m + 1)) : Prop :=
  ∀ j ≤ m, ∀ I, (a.coeff j).coeff I ∈ Φ (Finsupp.weight ω I - p ^ j * (γ - 2 * j))

private theorem sumMembership_11 {K S μ α : Type} [Field K] [CommRing S] [Algebra K S]
    {Φ : ℤ → Submodule K S} {ω : (elimInr fun _ : μ => m + 1) → ℤ} {γ : ℤ}
    (haddImpl : ∀ a b, IsLocalRingIdealCondition (p := p) Φ ω γ a → IsLocalRingIdealCondition Φ ω γ b → IsLocalRingIdealCondition Φ ω γ (a + b))
    (s : Finset α) {f : α → WittVector p (idealMvPowerSeries S fun _ : μ => m + 1)} (h : ∀ k, IsLocalRingIdealCondition Φ ω γ (f k)) :
    IsLocalRingIdealCondition Φ ω γ (∑ k ∈ s, f k) := by
  classical
  induction s using Finset.induction_on with
  | empty => intro j _ I; simp
  | insert k s hk ih => rw [Finset.sum_insert hk]; exact haddImpl _ _ (h k) ih

omit [Fact p.Prime] in
private theorem finsuppIdentity_94 {ι : Type} [Fintype ι] [DecidableEq ι] (g : ℕ → ℤ) (s : ι → ℤ)
    (b : ProjectiveVarietiesCondition fun _ : ι => m + 1) :
    Finsupp.weight (fun v : elimInr (fun _ : ι => m + 1) => (p : ℤ) ^ v.1.2 * (g v.1.2 + s v.1.1)) b =
      Finsupp.weight (fun v : elimInr (fun _ : ι => m + 1) => (p : ℤ) ^ v.1.2 * g v.1.2) b +
        ∑ l, s l * (mapDomainEqDegree p b l : ℤ) := by
  simp only [Finsupp.weight_eq_sum, mapDomainEqDegree, smul_eq_mul, nsmul_eq_mul, Nat.cast_sum, Nat.cast_mul,
    Nat.cast_ite, Nat.cast_pow, Nat.cast_zero, Finset.mul_sum]
  rw [Finset.sum_comm (s := Finset.univ (α := ι)), ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun v _ => ?_
  simp only [mul_ite, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
  ring

omit [Fact p.Prime] in
private theorem finsuppEqIndex {κ : Type} [Finite κ] {Γ : ℕ} (hΓ : 2 * m ≤ Γ)
    (I : ProjectiveVarietiesCondition fun _ : κ => m + 1) :
    (index p m Γ I : ℤ) =
      Finsupp.weight
        (fun v : elimInr (fun _ : κ => m + 1) => (p : ℤ) ^ v.1.2 * ((Γ : ℤ) - 2 * v.1.2)) I := by
  have := Fintype.ofFinite κ
  simp only [index, Finsupp.weight_eq_sum, smul_eq_mul, nsmul_eq_mul, Nat.cast_sum, Nat.cast_mul,
    Nat.cast_pow]
  refine Finset.sum_congr rfl fun v _ => ?_
  have hvImpl : v.1.2 < m + 1 := v.2
  rw [Nat.cast_sub (by omega)]
  push_cast
  ring

omit [Fact p.Prime] in
private theorem finsuppIdentity_84 {ι : Type} [Finite ι] (b : ProjectiveVarietiesCondition fun _ : ι => m + 1) :
    2 * (Finsupp.weight (fun v : elimInr (fun _ : ι => m + 1) => v.1.2 * p ^ v.1.2) b : ℤ) =
      Finsupp.weight
        (fun v : elimInr (fun _ : ι => m + 1) => (p : ℤ) ^ v.1.2 * (2 * (v.1.2 : ℤ))) b := by
  have := Fintype.ofFinite ι
  simp only [Finsupp.weight_eq_sum, smul_eq_mul, nsmul_eq_mul, Nat.cast_sum, Nat.cast_mul,
    Nat.cast_pow, Finset.mul_sum]
  refine Finset.sum_congr rfl fun v _ => ?_
  ring

end rowInProof_12

section Main
variable {p : ℕ} [Fact p.Prime] {m : ℕ}

private theorem centerInvariant (hS : PhaseSurjectiveSurjectivePhaseData) {K κ μ : Type} [Field K] [CharP K p] [Fintype κ] [Fintype μ]
    [DecidableEq κ] [DecidableEq μ] {Γ : ℕ} (hΓ : 2 * m ≤ Γ) (r : κ → ℤ) (c : μ → ℤ)
    (I' : ProjectiveVarietiesCondition fun _ : κ => m + 1) (I : ProjectiveVarietiesCondition fun _ : μ => m + 1) {b : ProjectiveVarietiesCondition fun _ : κ × μ => m + 1}
    (hb : b ∈ (change p m κ μ K I' I).support) :
    2 * (Finsupp.weight (fun v : elimInr (fun _ : κ × μ => m + 1) => v.1.2 * p ^ v.1.2) b : ℤ) +
        ∑ i, r i * (((∑ k, mapDomainEqDegree p b (i, k) : ℕ) : ℤ) - mapDomainEqDegree p I' i) +
        ∑ k, c k * (((∑ i, mapDomainEqDegree p b (i, k) : ℕ) : ℤ) - mapDomainEqDegree p I k) ≤
      (index p m Γ I : ℤ) - index p m Γ I' := by
  have h := hS p m K (idealMvPowerSeries K fun _ : κ × μ => m + 1) μ
    (indicatorIdentity fun v : elimInr (fun _ : κ × μ => m + 1) =>
      (p : ℤ) ^ v.1.2 * (2 * (v.1.2 : ℤ) + (r v.1.1.1 + c v.1.1.2)))
    (fun v : elimInr (fun _ : μ => m + 1) => (p : ℤ) ^ v.1.2 * (((Γ : ℤ) - 2 * v.1.2) + c v.1.1))
    (monotoneIndicatorIdentity _) (mvPolynomialMemIndicatorIdentity _) (indicatorIdentity_22 _)
  dsimp only at h
  obtain ⟨haddImpl, hmul, logHeightLeFinrank⟩ := h
  have hη : ∀ i, IsLocalRingIdealCondition (p := p) (m := m)
      (indicatorIdentity (K := K) fun v : elimInr (fun _ : κ × μ => m + 1) =>
        (p : ℤ) ^ v.1.2 * (2 * (v.1.2 : ℤ) + (r v.1.1.1 + c v.1.1.2)))
      (fun v : elimInr (fun _ : μ => m + 1) => (p : ℤ) ^ v.1.2 * (((Γ : ℤ) - 2 * v.1.2) + c v.1.1))
      ((Γ : ℤ) - r i)
      (row p m (Matrix.of fun i k => aevalIdentity p (fun _ : κ × μ => m + 1) K (i, k)) i) := by
    intro i
    refine sumMembership_11 (fun a b ha hb => (haddImpl _ a b ha hb).1) _ fun k => ?_
    have e : -(r i + c k) + ((Γ : ℤ) + c k) = Γ - r i := by ring
    rw [← e]
    refine hmul _ _ _ _ (fun j hj I => ?_) (fun j hj I => ?_)
    · rw [WittVector.map_coeff, Matrix.of_apply, aevalIdentityEqZero, addIdentity_622 hj]
      erw [coeff_C]
      split_ifs with h0
      · subst h0
        apply mvPolynomialMemIndicatorIdentity_2
        simp only [map_zero, zero_sub]
        apply le_of_eq
        ring
      · exact Submodule.zero_mem _
    · rw [aevalIdentityEqZero, addIdentity_622 hj]
      erw [coeff_X]
      split_ifs with h1
      · subst h1
        erw [Finsupp.weight_single, one_smul]
        convert mvPolynomialMemIndicatorIdentity (K := K) _ using 2
        ring
      · exact Submodule.zero_mem _
  have hmem := logHeightLeFinrank κ (fun i => (Γ : ℤ) - r i) _ hη I' I
  have hbw := (mem_restrictSupport_iff _).1 hmem hb
  simp only [Set.mem_ofPred_eq] at hbw
  have e1 := finsuppIdentity_94 (p := p) (m := m) (fun j => 2 * (j : ℤ))
    (fun q : κ × μ => r q.1 + c q.2) b
  have e2 := finsuppIdentity_94 (p := p) (m := m) (fun j => (Γ : ℤ) - 2 * j) c I
  have e3Impl := finsuppIdentity_94 (p := p) (m := m) (fun j => (Γ : ℤ) - 2 * j) (fun i => -r i) I'
  have e4 : (fun v : elimInr (fun _ : κ => m + 1) =>
        (p : ℤ) ^ v.1.2 * ((Γ - r v.1.1) - 2 * (v.1.2 : ℤ))) =
      fun v => (p : ℤ) ^ v.1.2 * (((Γ : ℤ) - 2 * v.1.2) + -r v.1.1) := funext fun v => by ring
  dsimp only at e1 e2 e3Impl
  rw [e4] at hbw
  rw [e1, e2, e3Impl, ← finsuppEqIndex hΓ, ← finsuppEqIndex hΓ, ← finsuppIdentity_84] at hbw
  rw [Fintype.sum_prod_type] at hbw
  simp only [add_mul, Finset.sum_add_distrib, neg_mul, Finset.sum_neg_distrib] at hbw
  simp only [mul_sub, Finset.sum_sub_distrib, Nat.cast_sum, Finset.mul_sum]
  rw [Finset.sum_comm (f := fun k i => c k * (mapDomainEqDegree p b (i, k) : ℤ))]
  linarith

end Main

end ArithmeticFixedDegreeCondition_9

open ArithmeticFixedDegreeCondition_9 in
theorem centerInvariantZeroApply : ArithmeticFixedDegreeCondition_9 := by
  intro hS p _ m Γ K κ μ _ _ _ _ _ _ hΓ
  refine ⟨change p m κ μ K, fun I' I b hb => ?_,
    fun S _ _ a I => ⟨fun ι x ν Q => ?_, fun x Q => ?_⟩⟩
  · have h0 := centerInvariant hS hΓ 0 0 I' I hb
    simp only [Pi.zero_apply, zero_mul, Finset.sum_const_zero, add_zero] at h0
    have hn : (0 : ℤ) ≤ index p m Γ I' := Nat.cast_nonneg _
    have hw : (0 : ℤ) ≤
        (Finsupp.weight (fun v : elimInr (fun _ : κ × μ => m + 1) => v.1.2 * p ^ v.1.2) b : ℕ) :=
      Nat.cast_nonneg _
    refine ⟨fun i0 => ?_, fun mvPolynomialInProof => ?_, by omega⟩
    · have hp := centerInvariant hS hΓ (fun i => if i = i0 then (index p m Γ I : ℤ) + 1 else 0) 0 I' I hb
      have hm := centerInvariant hS hΓ (fun i => if i = i0 then -((index p m Γ I : ℤ) + 1) else 0) 0 I' I hb
      simp only [ite_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ite_true, Pi.zero_apply,
        Finset.sum_const_zero, add_zero] at hp hm
      have : ((∑ k, mapDomainEqDegree p b (i0, k) : ℕ) : ℤ) = mapDomainEqDegree p I' i0 := by
        by_contra hNeInProof
        rcases lt_or_gt_of_ne hNeInProof with h | h <;> nlinarith
      exact_mod_cast this
    · have hp := centerInvariant hS hΓ 0 (fun k => if k = mvPolynomialInProof then (index p m Γ I : ℤ) + 1 else 0) I' I hb
      have hm := centerInvariant hS hΓ 0 (fun k => if k = mvPolynomialInProof then -((index p m Γ I : ℤ) + 1) else 0) I' I hb
      simp only [ite_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ite_true, Pi.zero_apply,
        Finset.sum_const_zero, add_zero] at hp hm
      have : ((∑ i, mapDomainEqDegree p b (i, mvPolynomialInProof) : ℕ) : ℤ) = mapDomainEqDegree p I mvPolynomialInProof := by
        by_contra hNeInProof
        rcases lt_or_gt_of_ne hNeInProof with h | h <;> nlinarith
      exact_mod_cast this
  · rw [filterEqAeval, coeffEqSupport_3]
    exact Finset.sum_congr rfl fun I' _ => by rw [rowIdentity_7]
  · rw [filterEqRow, coeffEqSupport_3]
    exact Finset.sum_congr rfl fun I' _ => by rw [rowIdentity_7]

end Arithmetic.FixedDegree

end

noncomputable section
namespace Arithmetic.FixedDegree
open MvPolynomial ArithmeticProofFramework.PrimePowerModules.WittCoordinatePolynomials Arithmetic.V Arithmetic.V.GrowthSteps

theorem hfinCompHspanMap : PrimeCharPCondition_59 → PrimeCharPCondition_43 → PrimeCharPCondition_62 → PrimeCharPCondition_65 →
    PrimeCharPCondition_60 → ArithmeticFixedDegreeCondition_2 := by
  intro hG hfinComp hPeriodPair hfinComp_2 hSE hSLImpl locInProof_62 hGNotMemIdeal p _ m Γ θ B T d c K S ι κ η _ _ _ _ _ _ _ Q x ν w 𝔅 I k
    hΓ hBLtP hB hQ spacesInProof hspanImpl finrankLog_3 hidx htwImpl
  obtain ⟨G, h1, h2, h3, h4⟩ := hG locInProof_62 p m Γ θ d K S ι κ Q x 𝔅 I k hΓ hQ finrankLog_3 hidx
  rw [h1 ν]
  refine hSE hSLImpl p m c d K S ι κ η ν w 𝔅 k G hspanImpl ?_ h4
  refine hfinComp_2 hPeriodPair hGNotMemIdeal p m B d K _ ι (submoduleMvPolynomial_8 𝔅) G hBLtP hB h3 ?_
  intro a ha e he
  rw [h2 a] at he
  refine hfinComp p m B T K _ ι κ Q (Pt.map C x) (matrixWittVector_5 p m S ι κ) a k I ha spacesInProof htwImpl e ?_
  rw [MvPolynomial.mem_support_iff]
  intro h0
  exact he (h0 ▸ (submoduleMvPolynomial_8 𝔅).zero_mem)

end Arithmetic.FixedDegree

end
