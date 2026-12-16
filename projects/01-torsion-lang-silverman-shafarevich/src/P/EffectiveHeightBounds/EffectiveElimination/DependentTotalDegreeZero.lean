module
public import P.EffectiveHeightBounds.EffectiveElimination.WittStructureIntWittAdd

@[expose] public section

noncomputable section

namespace Arithmetic.AbelianHeights

open ArithmeticProofFramework ArithmeticProofFramework.PrimePowerModules.WittCoordinatePolynomials MvPolynomial Arithmetic

namespace DependentFrobeniusDefTheory

variable {ι : Type}

variable (p : ℕ) [Fact p.Prime]

variable [Fintype ι] [DecidableEq ι] (V : DependentEqnMvPolynomialDependent ι)

def idealWittVector_2 (γ : ℝ) : Set (idealMvPowerSeries (ResidueGeometry.PrimeFieldClosure p) (fun _ : ι => 2)) :=
  {F | ∃ B : V.dependent → idealMvPowerSeries (ResidueGeometry.PrimeFieldClosure p) (fun _ : ι => 2),
    (∀ i, B i ∈ submoduleDep p _ _ 1 γ) ∧ F = ∑ i, B i * (V.evalEqZero_4 p i).coeff 1}

omit [Fintype ι] in
theorem zeroMembership_3 (γ : ℝ) : 0 ∈ idealWittVector_2 p V γ :=
  ⟨0, fun _ => Submodule.zero_mem _, by simp⟩

omit [Fintype ι] in
theorem addMembership_55 {γ : ℝ} {F G : idealMvPowerSeries (ResidueGeometry.PrimeFieldClosure p) (fun _ : ι => 2)}
    (hF : F ∈ idealWittVector_2 p V γ) (hG : G ∈ idealWittVector_2 p V γ) :
    F + G ∈ idealWittVector_2 p V γ := by
  obtain ⟨B, hB, rfl⟩ := hF
  obtain ⟨B', hB', rfl⟩ := hG
  exact ⟨B + B', fun i => Submodule.add_mem _ (hB i) (hB' i),
    by simp [add_mul, Finset.sum_add_distrib]⟩

omit [Fintype ι] in
theorem fMembership_42 {γ γ' : ℝ} (h : γ ≤ γ') {F : idealMvPowerSeries (ResidueGeometry.PrimeFieldClosure p) (fun _ : ι => 2)}
    (hF : F ∈ idealWittVector_2 p V γ) : F ∈ idealWittVector_2 p V γ' := by
  obtain ⟨B, hB, rfl⟩ := hF
  exact ⟨B, fun i => qMemDep (hB i) h, rfl⟩

omit [Fintype ι] in
theorem mulMemAdd_33 {γ γ' : ℝ} {G F : idealMvPowerSeries (ResidueGeometry.PrimeFieldClosure p) (fun _ : ι => 2)}
    (hG : G ∈ submoduleDep p (fun _ : ι => 2) (ResidueGeometry.PrimeFieldClosure p) 1 γ') (hF : F ∈ idealWittVector_2 p V γ) :
    G * F ∈ idealWittVector_2 p V (γ' + γ) := by
  obtain ⟨B, hB, rfl⟩ := hF
  exact ⟨fun i => G * B i, fun i => mulMemDep hG (hB i), by simp [Finset.mul_sum, mul_assoc]⟩

def AddSubmonoidTotalDegreeCondition (s N : ℕ) (Q : MvPolynomial ι (MvPolynomial ι (ResidueGeometry.PrimeFieldClosure p))) : Prop :=
  ∀ m ∈ Q.support, (∀ j ∈ V.dependent, m j = 0) ∧ m.degree ≤ s ∧ (Q.coeff m).totalDegree ≤ N

omit [Fintype ι] in
theorem AddSubmonoidTotalDegreeCondition.mono {s s' N N' : ℕ}
    {Q : MvPolynomial ι (MvPolynomial ι (ResidueGeometry.PrimeFieldClosure p))}
    (h : AddSubmonoidTotalDegreeCondition p V s N Q) (hs : s ≤ s') (hN : N ≤ N') : AddSubmonoidTotalDegreeCondition p V s' N' Q :=
  fun m hm => ⟨(h m hm).1, (h m hm).2.1.trans hs, (h m hm).2.2.trans hN⟩

omit [Fintype ι] in
theorem AddSubmonoidTotalDegreeCondition.add {s N : ℕ} {Q Q' : MvPolynomial ι (MvPolynomial ι (ResidueGeometry.PrimeFieldClosure p))}
    (h : AddSubmonoidTotalDegreeCondition p V s N Q) (h' : AddSubmonoidTotalDegreeCondition p V s N Q') : AddSubmonoidTotalDegreeCondition p V s N (Q + Q') := by
  intro m hm
  rw [AddMonoidAlgebra.coeff_add, Finsupp.add_apply]
  rcases Finset.mem_union.1 (support_add hm) with hm | hm
  · by_cases hm' : m ∈ Q'.support
    · exact ⟨(h m hm).1, (h m hm).2.1,
        (totalDegree_add _ _).trans (max_le (h m hm).2.2 (h' m hm').2.2)⟩
    · rw [notMem_support_iff.1 hm', add_zero]
      exact h m hm
  · by_cases hm' : m ∈ Q.support
    · exact ⟨(h' m hm).1, (h' m hm).2.1,
        (totalDegree_add _ _).trans (max_le (h m hm').2.2 (h' m hm).2.2)⟩
    · rw [notMem_support_iff.1 hm', zero_add]
      exact h' m hm

omit [Fintype ι] in
theorem AddSubmonoidTotalDegreeCondition.mul {s s' N N' : ℕ}
    {Q Q' : MvPolynomial ι (MvPolynomial ι (ResidueGeometry.PrimeFieldClosure p))}
    (h : AddSubmonoidTotalDegreeCondition p V s N Q) (h' : AddSubmonoidTotalDegreeCondition p V s' N' Q') :
    AddSubmonoidTotalDegreeCondition p V (s + s') (N + N') (Q * Q') := by
  intro m hm
  obtain ⟨a, ha, b, hb, rfl⟩ := Finset.mem_add.1 (support_mul Q Q' hm)
  refine ⟨fun j hj => by simp [(h a ha).1 j hj, (h' b hb).1 j hj], ?_, ?_⟩
  · rw [map_add]
    exact Nat.add_le_add (h a ha).2.1 (h' b hb).2.1
  · rw [coeff_mul]
    refine (totalDegree_finsetSum _ _).trans (Finset.sup_le fun x _ => ?_)
    by_cases hx1 : x.1 ∈ Q.support
    · by_cases hx2 : x.2 ∈ Q'.support
      · exact (totalDegree_mul _ _).trans (Nat.add_le_add (h _ hx1).2.2 (h' _ hx2).2.2)
      · rw [notMem_support_iff.1 hx2, mul_zero, totalDegree_zero]
        exact Nat.zero_le _
    · rw [notMem_support_iff.1 hx1, zero_mul, totalDegree_zero]
      exact Nat.zero_le _

omit [Fintype ι] in
theorem totalDegreeInProof_2 (g : MvPolynomial ι (ResidueGeometry.PrimeFieldClosure p)) :
    AddSubmonoidTotalDegreeCondition p V 0 g.totalDegree (C g) := by
  intro m hm
  obtain rfl : m = 0 := by
    by_contra hNeInProof
    exact mem_support_iff.1 hm (by simp [coeff_C, Ne.symm hNeInProof])
  exact ⟨fun _ _ => rfl, by simp, by simp [coeff_C]⟩

omit [Fintype ι] in
theorem mvPolynomialSubfield_6 {l : ι} (hl : l ∉ V.dependent) :
    AddSubmonoidTotalDegreeCondition p V 1 0 (X l : MvPolynomial ι (MvPolynomial ι (ResidueGeometry.PrimeFieldClosure p))) := by
  intro m hm
  rw [support_X, Finset.mem_singleton] at hm
  subst hm
  refine ⟨fun j hj => ?_, by simp, ?_⟩
  · have hlj : l ≠ j := fun h => hl (h ▸ hj)
    simp [hlj]
  · simp

omit [Fintype ι] in
theorem submoduleDepMembership_33 {s N : ℕ} {Q : MvPolynomial ι (MvPolynomial ι (ResidueGeometry.PrimeFieldClosure p))}
    (h : AddSubmonoidTotalDegreeCondition p V s N Q) :
    mvPolynomialInProof_160 _ Q ∈ submoduleDep p (fun _ : ι => 2) (ResidueGeometry.PrimeFieldClosure p) 1 ((N : ℝ) / p + s) := by
  rw [mvPolynomialEqSupport_2]
  refine Submodule.sum_mem _ fun m hm => ?_
  refine qMemDep (mulMemDep (mvPolynomialMemSubmoduleDep_2 p _ _) (modularFormMemSubmoduleDep p _ m)) ?_
  have hp0 : (0 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
  have h1 : ((Q.coeff m).totalDegree : ℝ) ≤ N := by exact_mod_cast (h m hm).2.2
  have h2 : ((m.degree : ℕ) : ℝ) ≤ s := by exact_mod_cast (h m hm).2.1
  have h3 : ((Q.coeff m).totalDegree : ℝ) / p ≤ N / p := div_le_div_of_nonneg_right h1 hp0.le
  linarith

def SubfieldCondition (s N : ℕ) (κ : ℝ) (F : idealMvPowerSeries (ResidueGeometry.PrimeFieldClosure p) (fun _ : ι => 2)) : Prop :=
  ∃ Q, AddSubmonoidTotalDegreeCondition p V s N Q ∧ V.subfieldInProof_11 p ^ s * F - mvPolynomialInProof_160 _ Q ∈ idealWittVector_2 p V κ

omit [Fintype ι] in
theorem SubfieldCondition.lamInProof_2 {s N N' : ℕ} {κ κ' : ℝ} {F : idealMvPowerSeries (ResidueGeometry.PrimeFieldClosure p) (fun _ : ι => 2)}
    (h : SubfieldCondition p V s N κ F) (hN : N ≤ N') (hκ : κ ≤ κ') : SubfieldCondition p V s N' κ' F := by
  obtain ⟨Q, hQ, hF⟩ := h
  exact ⟨Q, AddSubmonoidTotalDegreeCondition.mono p V hQ le_rfl hN, fMembership_42 p V hκ hF⟩

omit [Fintype ι] in
theorem subfieldCondition_3 : SubfieldCondition p V 0 0 0 1 := by
  refine ⟨C 1, AddSubmonoidTotalDegreeCondition.mono p V (totalDegreeInProof_2 p V 1) le_rfl (by simp), ?_⟩
  simpa [mvPolynomialInProof_160] using zeroMembership_3 p V 0

omit [Fintype ι] [DecidableEq ι] in
theorem mvPolynomialIdentity_101 (K : Type) [CommRing K] (g : MvPolynomial ι K) :
    mvPolynomialInProof_160 K (C g) = mvPolynomialInProof_201 K g := by
  simp [mvPolynomialInProof_160]

omit [Fintype ι] [DecidableEq ι] in
theorem elimInrMemSubmoduleDep_3 (l : ι) :
    (X (elimInr_2 l) : idealMvPowerSeries (ResidueGeometry.PrimeFieldClosure p) (fun _ : ι => 2)) ∈
      submoduleDep p (fun _ : ι => 2) (ResidueGeometry.PrimeFieldClosure p) 1 (1 / p) := by
  have h := mvPolynomialMemSubmoduleDep_2 p (ResidueGeometry.PrimeFieldClosure p) (X l)
  simpa [mvPolynomialInProof_201] using h

omit [Fintype ι] [DecidableEq ι] in
theorem subfieldMemSubmoduleDep_22 (l : ι) :
    (X (elimInr_22 l) : idealMvPowerSeries (ResidueGeometry.PrimeFieldClosure p) (fun _ : ι => 2)) ∈
      submoduleDep p (fun _ : ι => 2) (ResidueGeometry.PrimeFieldClosure p) 1 1 := by
  have h := modularFormMemSubmoduleDep p (ResidueGeometry.PrimeFieldClosure p) (Finsupp.single l 1)
  simpa [modularFormInProof_6, Finsupp.prod_single_index] using h

omit [Fintype ι] in
theorem subfieldMemSubmoduleDep_23 :
    V.subfieldInProof_11 p ∈ submoduleDep p (fun _ : ι => 2) (ResidueGeometry.PrimeFieldClosure p) 1 V.Δ.totalDegree := by
  have hp0 : (0 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
  rw [subfieldEqMvPolynomial]
  refine qMemDep (powMemDep (mvPolynomialMemSubmoduleDep_2 p _ _) p) ?_
  have : (((map (Int.castRingHom (ResidueGeometry.PrimeFieldClosure p)) V.Δ).totalDegree : ℕ) : ℝ) ≤
      V.Δ.totalDegree := by exact_mod_cast mvPolynomialLeTotalDegree _ _
  rw [mul_div_assoc', div_le_iff₀ hp0]
  nlinarith

omit [Fintype ι] in
theorem SubfieldCondition.subfieldConditionElimInr_2 {s N : ℕ} {κ : ℝ} {F : idealMvPowerSeries (ResidueGeometry.PrimeFieldClosure p) (fun _ : ι => 2)}
    (h : SubfieldCondition p V s N κ F) (l : ι) :
    SubfieldCondition p V s (N + 1) (κ + 1 / p) (X (elimInr_2 l) * F) := by
  obtain ⟨Q, hQ, hF⟩ := h
  refine ⟨C (X l) * Q,
    AddSubmonoidTotalDegreeCondition.mono p V (AddSubmonoidTotalDegreeCondition.mul p V (totalDegreeInProof_2 p V (X l)) hQ) (by omega) (by simp; omega),
    ?_⟩
  have e : V.subfieldInProof_11 p ^ s * (X (elimInr_2 l) * F) - mvPolynomialInProof_160 _ (C (X l) * Q) =
      X (elimInr_2 l) * (V.subfieldInProof_11 p ^ s * F - mvPolynomialInProof_160 _ Q) := by
    rw [map_mul, mvPolynomialIdentity_101]
    simp only [mvPolynomialInProof_201, aeval_X]
    ring
  rw [e, add_comm κ]
  exact mulMemAdd_33 p V (elimInrMemSubmoduleDep_3 p l) hF

omit [Fintype ι] in
theorem SubfieldCondition.subfieldConditionInfinitePlace_2 {s N M : ℕ} {κ infinitePlaceInProof R : ℝ}
    {F : idealMvPowerSeries (ResidueGeometry.PrimeFieldClosure p) (fun _ : ι => 2)} (h : SubfieldCondition p V s N κ F) (hκ : 0 ≤ κ)
    (hInfinitePlaceNonneg : 0 ≤ infinitePlaceInProof) (l : ι) (L : MvPolynomial ι (MvPolynomial ι (ResidueGeometry.PrimeFieldClosure p)))
    (hL : AddSubmonoidTotalDegreeCondition p V 1 M L)
    (hI : V.subfieldInProof_11 p * X (elimInr_22 l) - mvPolynomialInProof_160 _ L ∈ idealWittVector_2 p V infinitePlaceInProof)
    (hR : (N : ℝ) / p + s ≤ R) :
    SubfieldCondition p V (s + 1) (M + N) (κ + (infinitePlaceInProof + V.Δ.totalDegree + 1 + R))
      (X (elimInr_22 l) * F) := by
  obtain ⟨Q, hQ, hF⟩ := h
  refine ⟨L * Q, AddSubmonoidTotalDegreeCondition.mono p V (AddSubmonoidTotalDegreeCondition.mul p V hL hQ) (by omega) le_rfl, ?_⟩
  have e : V.subfieldInProof_11 p ^ (s + 1) * (X (elimInr_22 l) * F) - mvPolynomialInProof_160 _ (L * Q) =
      (V.subfieldInProof_11 p * X (elimInr_22 l)) * (V.subfieldInProof_11 p ^ s * F - mvPolynomialInProof_160 _ Q) +
        mvPolynomialInProof_160 _ Q * (V.subfieldInProof_11 p * X (elimInr_22 l) - mvPolynomialInProof_160 _ L) := by
    rw [map_mul]
    ring
  rw [e]
  have hValueNonneg_26 : (0 : ℝ) ≤ V.Δ.totalDegree := by positivity
  have hR0Impl : (0 : ℝ) ≤ R := le_trans (by positivity) hR
  refine addMembership_55 p V (fMembership_42 p V ?_
    (mulMemAdd_33 p V (mulMemDep (subfieldMemSubmoduleDep_23 p V) (subfieldMemSubmoduleDep_22 p l)) hF))
    (fMembership_42 p V ?_ (mulMemAdd_33 p V (submoduleDepMembership_33 p V hQ) hI))
  · linarith
  · linarith

omit [Fintype ι] in
theorem SubfieldCondition.totalDegreeInProof {s N : ℕ} {κ : ℝ} {F : idealMvPowerSeries (ResidueGeometry.PrimeFieldClosure p) (fun _ : ι => 2)}
    (h : SubfieldCondition p V s N κ F) :
    SubfieldCondition p V (s + 1) (p * V.Δ.totalDegree + N) (V.Δ.totalDegree + κ) F := by
  obtain ⟨Q, hQ, hF⟩ := h
  refine ⟨C (map (Int.castRingHom (ResidueGeometry.PrimeFieldClosure p)) V.Δ ^ p) * Q,
    AddSubmonoidTotalDegreeCondition.mono p V (AddSubmonoidTotalDegreeCondition.mul p V (totalDegreeInProof_2 p V _) hQ) (by omega) ?_, ?_⟩
  · refine Nat.add_le_add_right ((totalDegree_pow _ _).trans ?_) _
    exact Nat.mul_le_mul_left _ (mvPolynomialLeTotalDegree _ _)
  · have e : V.subfieldInProof_11 p ^ (s + 1) * F -
        mvPolynomialInProof_160 _ (C (map (Int.castRingHom (ResidueGeometry.PrimeFieldClosure p)) V.Δ ^ p) * Q) =
        V.subfieldInProof_11 p * (V.subfieldInProof_11 p ^ s * F - mvPolynomialInProof_160 _ Q) := by
      rw [map_mul, mvPolynomialIdentity_101, map_pow, ← subfieldEqMvPolynomial]
      ring
    rw [e]
    exact mulMemAdd_33 p V (subfieldMemSubmoduleDep_23 p V) hF

omit [Fintype ι] in
theorem AddSubmonoidTotalDegreeCondition.existsCharZeroIsAlgClosed {s N : ℕ} {Q : MvPolynomial ι (MvPolynomial ι (ResidueGeometry.PrimeFieldClosure p))}
    (h : AddSubmonoidTotalDegreeCondition p V s N Q) : AddSubmonoidTotalDegreeCondition p V s N (-Q) := by
  intro m hm
  rw [support_neg] at hm
  rw [coeff_neg, totalDegree_neg]
  exact h m hm

omit [Fintype ι] in
theorem AddSubmonoidTotalDegreeCondition.mprInProof {s N : ℕ} {α : Type} (t : Finset α)
    (f : α → MvPolynomial ι (MvPolynomial ι (ResidueGeometry.PrimeFieldClosure p)))
    (h : ∀ a ∈ t, AddSubmonoidTotalDegreeCondition p V s N (f a)) : AddSubmonoidTotalDegreeCondition p V s N (∑ a ∈ t, f a) :=
  Finset.sum_induction f (AddSubmonoidTotalDegreeCondition p V s N) (fun _ _ => AddSubmonoidTotalDegreeCondition.add p V)
    (fun m hm => by simp at hm) h

omit [Fintype ι] in
theorem SubfieldCondition.subfieldConditionElimInr {s N : ℕ} {κ : ℝ} {F : idealMvPowerSeries (ResidueGeometry.PrimeFieldClosure p) (fun _ : ι => 2)}
    (h : SubfieldCondition p V s N κ F) (l : ι) (e : ℕ) :
    SubfieldCondition p V s (N + e) (κ + e / p) (X (elimInr_2 l) ^ e * F) := by
  induction e with
  | zero => simpa using h
  | succ e ih =>
    have h1 := SubfieldCondition.subfieldConditionElimInr_2 p V ih l
    rw [pow_succ', mul_assoc]
    refine SubfieldCondition.lamInProof_2 p V h1 (by omega) (le_of_eq ?_)
    push_cast
    ring

omit [Fintype ι] in
theorem SubfieldCondition.subfieldConditionInfinitePlace {s N M : ℕ} {κ infinitePlaceInProof R : ℝ}
    {F : idealMvPowerSeries (ResidueGeometry.PrimeFieldClosure p) (fun _ : ι => 2)} (h : SubfieldCondition p V s N κ F) (hκ : 0 ≤ κ)
    (hInfinitePlaceNonneg : 0 ≤ infinitePlaceInProof) (l : ι) (L : MvPolynomial ι (MvPolynomial ι (ResidueGeometry.PrimeFieldClosure p)))
    (hL : AddSubmonoidTotalDegreeCondition p V 1 M L)
    (hI : V.subfieldInProof_11 p * X (elimInr_22 l) - mvPolynomialInProof_160 _ L ∈ idealWittVector_2 p V infinitePlaceInProof) (e : ℕ)
    (hR : ((N + e * M : ℕ) : ℝ) / p + (s + e) ≤ R) :
    SubfieldCondition p V (s + e) (N + e * M) (κ + e * (infinitePlaceInProof + V.Δ.totalDegree + 1 + R))
      (X (elimInr_22 l) ^ e * F) := by
  have hp0 : (0 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
  have hR0Impl : 0 ≤ R := le_trans (by positivity) hR
  induction e with
  | zero => simpa using h
  | succ e ih =>
    have hR' : ((N + e * M : ℕ) : ℝ) / p + (s + e) ≤ R := by
      refine le_trans ?_ hR
      have : ((N + e * M : ℕ) : ℝ) ≤ ((N + (e + 1) * M : ℕ) : ℝ) := by
        exact_mod_cast (by nlinarith : N + e * M ≤ N + (e + 1) * M)
      have := div_le_div_of_nonneg_right this hp0.le
      push_cast at this ⊢
      linarith
    have hκ' : 0 ≤ κ + e * (infinitePlaceInProof + V.Δ.totalDegree + 1 + R) := by positivity
    have h1 := SubfieldCondition.subfieldConditionInfinitePlace_2 (R := R) p V (ih hR') hκ' hInfinitePlaceNonneg l L hL hI
      (by push_cast at hR' ⊢; linarith)
    rw [pow_succ', mul_assoc, show s + (e + 1) = s + e + 1 by omega]
    refine SubfieldCondition.lamInProof_2 p V h1 (by nlinarith) (le_of_eq ?_)
    push_cast
    ring

omit [Fintype ι] in
theorem SubfieldCondition.subfieldConditionTotalDegree {s N : ℕ} {κ : ℝ} {F : idealMvPowerSeries (ResidueGeometry.PrimeFieldClosure p) (fun _ : ι => 2)}
    (h : SubfieldCondition p V s N κ F) (t : ℕ) :
    SubfieldCondition p V (s + t) (N + t * (p * V.Δ.totalDegree)) (κ + t * V.Δ.totalDegree) F := by
  induction t with
  | zero => simpa using h
  | succ t ih =>
    have h1 := SubfieldCondition.totalDegreeInProof p V ih
    rw [show s + (t + 1) = s + t + 1 by omega]
    refine SubfieldCondition.lamInProof_2 p V h1 (by nlinarith) (le_of_eq ?_)
    push_cast
    ring

omit [Fintype ι] in
theorem subfieldCondition_2 (s N : ℕ) (κ : ℝ) : SubfieldCondition p V s N κ 0 := by
  refine ⟨0, fun m hm => by simp at hm, ?_⟩
  simpa using zeroMembership_3 p V κ

omit [Fintype ι] in
theorem SubfieldCondition.add {s N : ℕ} {κ : ℝ} {F G : idealMvPowerSeries (ResidueGeometry.PrimeFieldClosure p) (fun _ : ι => 2)}
    (hF : SubfieldCondition p V s N κ F) (hG : SubfieldCondition p V s N κ G) : SubfieldCondition p V s N κ (F + G) := by
  obtain ⟨Q, hQ, h1⟩ := hF
  obtain ⟨Q', hQ', h2⟩ := hG
  refine ⟨Q + Q', AddSubmonoidTotalDegreeCondition.add p V hQ hQ', ?_⟩
  have e : V.subfieldInProof_11 p ^ s * (F + G) - mvPolynomialInProof_160 _ (Q + Q') =
      (V.subfieldInProof_11 p ^ s * F - mvPolynomialInProof_160 _ Q) + (V.subfieldInProof_11 p ^ s * G - mvPolynomialInProof_160 _ Q') := by
    rw [map_add]
    ring
  rw [e]
  exact addMembership_55 p V h1 h2

omit [Fintype ι] in
theorem SubfieldCondition.polynomialNatAbs {s N : ℕ} {κ : ℝ} {F : idealMvPowerSeries (ResidueGeometry.PrimeFieldClosure p) (fun _ : ι => 2)}
    (hF : SubfieldCondition p V s N κ F) (c : ResidueGeometry.PrimeFieldClosure p) : SubfieldCondition p V s N κ (C c * F) := by
  obtain ⟨Q, hQ, h1⟩ := hF
  refine ⟨C (C c) * Q, AddSubmonoidTotalDegreeCondition.mono p V (AddSubmonoidTotalDegreeCondition.mul p V (totalDegreeInProof_2 p V (C c)) hQ)
    (by omega) (by simp), ?_⟩
  have e : V.subfieldInProof_11 p ^ s * (C c * F) - mvPolynomialInProof_160 _ (C (C c) * Q) =
      C c * (V.subfieldInProof_11 p ^ s * F - mvPolynomialInProof_160 _ Q) := by
    rw [map_mul, mvPolynomialIdentity_101]
    simp only [mvPolynomialInProof_201, aeval_C, algebraMap_eq]
    ring
  rw [e]
  have hc : (C c : idealMvPowerSeries (ResidueGeometry.PrimeFieldClosure p) (fun _ : ι => 2)) ∈
      submoduleDep p (fun _ : ι => 2) (ResidueGeometry.PrimeFieldClosure p) 1 0 := by
    have h2 := mvPolynomialMemSubmoduleDep_2 (ι := ι) p (ResidueGeometry.PrimeFieldClosure p) (C c)
    simpa [mvPolynomialInProof_201] using h2
  simpa using mulMemAdd_33 p V hc h1

def finsuppWeight_10 (a : ProjectiveVarietiesCondition (fun _ : ι => 2)) : ℕ :=
  Finsupp.weight (fun v : elimInr (fun _ : ι => 2) => v.1.2) a

def finsuppWeight_8 (a : ProjectiveVarietiesCondition (fun _ : ι => 2)) : ℕ :=
  Finsupp.weight (fun v : elimInr (fun _ : ι => 2) => 1 - v.1.2) a

omit [Fintype ι] [DecidableEq ι] in
theorem finsuppWeightIdentity_2 (a : ProjectiveVarietiesCondition (fun _ : ι => 2)) :
    asIdealEqP p 1 a = (finsuppWeight_8 a : ℝ) / p + finsuppWeight_10 a := by
  have hp0 : (p : ℝ) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
  induction a using Finsupp.induction with
  | zero => simp [asIdealEqP, finsuppWeight_8, finsuppWeight_10]
  | single_add v e a _ _ ih =>
    have h1 : asIdealEqP p 1 (Finsupp.single v e + a) = asIdealEqP p 1 (Finsupp.single v e) + asIdealEqP p 1 a :=
      map_add _ _ _
    have e1 : finsuppWeight_10 (Finsupp.single v e + a) = e * v.1.2 + finsuppWeight_10 a := by
      rw [finsuppWeight_10, finsuppWeight_10, map_add, Finsupp.weight_single, smul_eq_mul]
    have e2 : finsuppWeight_8 (Finsupp.single v e + a) = e * (1 - v.1.2) + finsuppWeight_8 a := by
      rw [finsuppWeight_8, finsuppWeight_8, map_add, Finsupp.weight_single, smul_eq_mul]
    have e3Impl : asIdealEqP p 1 (Finsupp.single v e) = e * ((p : ℝ) ^ (v.1.2 + 1) / (p : ℝ) ^ 2) := by
      rw [asIdealEqP, Finsupp.weight_single, nsmul_eq_mul]
      simp [natDegreeBound]
    rw [h1, ih, e1, e2, e3Impl]
    obtain ⟨⟨l, j⟩, hj⟩ := v
    have hj' : j < 2 := hj
    rcases (by omega : j = 0 ∨ j = 1) with rfl | rfl <;>
    · push_cast
      field_simp
      ring

omit [Fintype ι] [DecidableEq ι] in
theorem grpOverEqSubfield (g : MvPolynomial ι ℤ) :
    grpOver p (fun _ : ι => 2) (ResidueGeometry.PrimeFieldClosure p) (map (Int.castRingHom _) g) =
      mvPolynomialInProof_201 (ResidueGeometry.PrimeFieldClosure p) (map (Int.castRingHom _) g ^ p) := by
  induction g using MvPolynomial.induction_on with
  | C n =>
    have hn : ((n : MvPolynomial ι (ResidueGeometry.PrimeFieldClosure p))) ^ p = n := by
      rw [← frobenius_def, map_intCast]
    simp [mvPolynomialInProof_201, hn]
  | add f g hf hg =>
    rw [map_add, map_add, hf, hg, add_pow_char, map_add]
  | mul_X f l hf =>
    rw [map_mul, map_mul, hf, mul_pow, map_mul]
    congr 1
    simp [grpOver, aevalIdentity, mvPolynomialInProof_201, elimInr_2]

end DependentFrobeniusDefTheory

end Arithmetic.AbelianHeights
