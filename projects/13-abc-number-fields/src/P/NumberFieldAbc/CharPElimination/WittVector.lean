import P.NumberFieldAbc.CharPElimination.DerivationEqInl
import P.NumberFieldAbc.HasseDerivatives.NatDegreeMvPolynomial

noncomputable section
namespace Arithmetic.FixedDegree
open ArithmeticProofFramework ArithmeticProofFramework.PrimePowerModules.WittCoordinatePolynomials MvPolynomial Arithmetic.V Arithmetic.WittVectorMethod.RationalPointInProof
open Arithmetic.V.DegreeOneTransfer (specialize XIdentityGetCondition LeadInlCarrier InrInlCarrier)
open Arithmetic.V.EffectiveForm (Bounded)
open ArithmeticProofFramework.ResidueGeometry (PrimeFieldClosure)
open Fintype (card)
open Arithmetic.AllDegreesForm

namespace IsUnitOfDvdOneLawsTheory

section Laws
variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] [CharP K p] {n : ℕ} {η S : Type} [CommRing S]
  [Algebra K S] {x : η → WittVector p S}

theorem gcongrInProof (hL : UniformlyEncardCondition.PrimeCharPCondition_2) {c c' : ℝ} {a : WittVector p S}
    (h : UniformlyEncardCondition.OfEquivEquivCondition p K n x c a)
    (hc : c ≤ c') : UniformlyEncardCondition.OfEquivEquivCondition p K n x c' a := fun j hj => by
  have hle : c * (p : ℝ) ^ (j + 1) / (p : ℝ) ^ n ≤ c' * (p : ℝ) ^ (j + 1) / (p : ℝ) ^ n := by gcongr
  exact (hL p K n η S x).1 hle (h j hj)

theorem gcongrInProof_2 (hL : UniformlyEncardCondition.PrimeCharPCondition_2) {c c' : ℕ} {a : WittVector p S}
    (h : UniformlyEncardCondition.OfEquivEquivCondition p K n x c a)
    (hc : c ≤ c') : UniformlyEncardCondition.OfEquivEquivCondition p K n x c' a :=
  gcongrInProof hL h (Nat.cast_le.2 hc)

omit [CharP K p] in
theorem wittVector_12 (c : ℝ) : UniformlyEncardCondition.OfEquivEquivCondition p K n x c 0 := fun j _ => by
  rw [WittVector.zero_coeff]; exact Submodule.zero_mem _

omit [CharP K p] in
theorem wittVectorAlgebraMap (w : WittVector p K) (c : ℕ) :
    UniformlyEncardCondition.OfEquivEquivCondition p K n x c (WittVector.map (algebraMap K S) w) := fun j _ => by
  rw [WittVector.map_coeff]
  refine UniformlyEncardCondition.monotoneInProof_3 p K n x ?_ (UniformlyEncardCondition.algebraMapMemSubmodule_2 p K n x _)
  positivity

theorem castOne (hL : UniformlyEncardCondition.PrimeCharPCondition_2) (l : η) : UniformlyEncardCondition.OfEquivEquivCondition p K n x ((1 : ℕ) : ℝ) (x l) := by
  rw [Nat.cast_one]; exact (hL p K n η S x).2.2.2.1 l

theorem wittVector_27 (hL : UniformlyEncardCondition.PrimeCharPCondition_2) (c : ℕ) (m : ℤ) :
    UniformlyEncardCondition.OfEquivEquivCondition p K n x c (m : WittVector p S) :=
  gcongrInProof hL ((hL p K n η S x).2.2.2.2.1 m) (Nat.cast_nonneg c)

theorem arithmeticFixedDegree (hL : UniformlyEncardCondition.PrimeCharPCondition_2) {c : ℕ} {a b : WittVector p S}
    (ha : UniformlyEncardCondition.OfEquivEquivCondition p K n x c a)
    (hb : UniformlyEncardCondition.OfEquivEquivCondition p K n x c b) : UniformlyEncardCondition.OfEquivEquivCondition p K n x c (a + b) :=
  ((hL p K n η S x).2.2.2.2.2.1 c a b ha hb).1

theorem lenInProof (hL : UniformlyEncardCondition.PrimeCharPCondition_2) {c c' : ℕ} {a b : WittVector p S}
    (ha : UniformlyEncardCondition.OfEquivEquivCondition p K n x c a)
    (hb : UniformlyEncardCondition.OfEquivEquivCondition p K n x c' b) : UniformlyEncardCondition.OfEquivEquivCondition p K n x ((c + c' : ℕ) : ℝ) (a * b) :=
  (hL p K n η S x).2.2.2.2.2.2.1 c c' a b ha hb

theorem wittVectorSucc (hL : UniformlyEncardCondition.PrimeCharPCondition_2) {c : ℕ} {a : WittVector p S}
    (ha : UniformlyEncardCondition.OfEquivEquivCondition p K n x c a) (m : ℕ) :
    UniformlyEncardCondition.OfEquivEquivCondition p K n x ((m * c : ℕ) : ℝ) (a ^ m) := by
  induction m with
  | zero => simpa using wittVector_27 hL (x := x) 0 1
  | succ m ih => rw [pow_succ, Nat.succ_mul]; exact lenInProof hL ih ha

theorem sumMembership_4 (hL : UniformlyEncardCondition.PrimeCharPCondition_2) {c : ℕ} {α : Type} (s : Finset α) (f : α → WittVector p S)
    (h : ∀ i ∈ s, UniformlyEncardCondition.OfEquivEquivCondition p K n x c (f i)) : UniformlyEncardCondition.OfEquivEquivCondition p K n x c (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using wittVector_12 (x := x) (K := K) (n := n) (c : ℝ)
  | insert i s hi ih =>
    rw [Finset.sum_insert hi]
    exact arithmeticFixedDegree hL (h i (Finset.mem_insert_self _ _))
        (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

theorem cardMembership_2 (hL : UniformlyEncardCondition.PrimeCharPCondition_2) {c : ℕ} {α : Type} (s : Finset α) (f : α → WittVector p S)
    (h : ∀ i ∈ s, UniformlyEncardCondition.OfEquivEquivCondition p K n x c (f i)) :
        UniformlyEncardCondition.OfEquivEquivCondition p K n x ((s.card * c : ℕ) : ℝ) (∏ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using wittVector_27 hL (x := x) 0 1
  | insert i s hi ih =>
    rw [Finset.prod_insert hi]
    refine gcongrInProof_2 hL (lenInProof hL (h i (Finset.mem_insert_self _ _))
      (ih fun j hj => h j (Finset.mem_insert_of_mem hj))) (le_of_eq ?_)
    rw [Finset.card_insert_of_notMem hi]
    ring

theorem evalCastRingHom_6 (hL : UniformlyEncardCondition.PrimeCharPCondition_2) {α : Type} (v : α → WittVector p S) {T g : ℕ}
    (hvImpl : ∀ i, UniformlyEncardCondition.OfEquivEquivCondition p K n x T (v i)) (f : MvPolynomial α ℤ) (hf : f.totalDegree ≤ g) :
    UniformlyEncardCondition.OfEquivEquivCondition p K n x ((g * T : ℕ) : ℝ) (eval₂Hom (Int.castRingHom (WittVector p S)) v f) := by
  classical
  rw [coe_eval₂Hom, eval₂_eq]
  refine sumMembership_4 hL _ _ fun d hd => ?_
  have hprodImpl : ∀ s : Finset α,
      UniformlyEncardCondition.OfEquivEquivCondition p K n x (((∑ i ∈ s, d i) * T : ℕ) : ℝ) (∏ i ∈ s, v i ^ d i) := by
    intro s
    induction s using Finset.induction_on with
    | empty => simpa using wittVector_27 hL (x := x) 0 1
    | insert i s hi ih =>
      rw [Finset.prod_insert hi, Finset.sum_insert hi]
      exact gcongrInProof_2 hL (lenInProof hL (wittVectorSucc hL (hvImpl i) (d i)) ih) (le_of_eq (by ring))
  have hdegImpl : (∑ i ∈ d.support, d i) ≤ g := (le_totalDegree hd).trans hf
  refine gcongrInProof_2 hL (lenInProof hL (wittVector_27 hL 0 (f.coeff d)) (hprodImpl d.support)) ?_
  rw [zero_add]
  exact Nat.mul_le_mul_right T hdegImpl

theorem elimGt_23 (hL : UniformlyEncardCondition.PrimeCharPCondition_2) {α β : Type} (c : α → WittVector p S)
    (z : β → WittVector p S) {T g : ℕ}
    (hc : ∀ i, UniformlyEncardCondition.OfEquivEquivCondition p K n x T (c i)) (hz : ∀ i, UniformlyEncardCondition.OfEquivEquivCondition p K n x T (z i))
    (f : MvPolynomial (α ⊕ β) ℤ) (hf : f.totalDegree ≤ g) :
        UniformlyEncardCondition.OfEquivEquivCondition p K n x ((g * T : ℕ) : ℝ) (derivationInProof_2 c z f) :=
  evalCastRingHom_6 hL (Sum.elim c z) (fun i => by
      cases i with | inl i => exact hc i | inr i => exact hz i) f hf

omit [Fact p.Prime] [CharP K p] in
theorem coeffMemPow_2 (hn : 0 < n) {c : ℕ} {a : WittVector p S} (h : UniformlyEncardCondition.OfEquivEquivCondition p K n x c a) :
    a.coeff 0 ∈ UniformlyEncardCondition.submoduleInProof_17 p K n x ((c : ℝ) * ((p : ℝ) / (p : ℝ) ^ n)) := by
  have h0 := h 0 hn
  rwa [zero_add, pow_one, mul_div_assoc] at h0

omit [CharP K p] in
theorem aevalMemAdjoin {σ : Type} (f : σ → S) {q : ℝ} (hq : 0 ≤ q)
    (hf : ∀ v, f v ∈ UniformlyEncardCondition.submoduleInProof_17 p K n x q)
    (P : MvPolynomial σ K) {D : ℕ} (hP : P.totalDegree ≤ D) :
        aeval f P ∈ UniformlyEncardCondition.submoduleInProof_17 p K n x (D * q) := by
  refine UniformlyEncardCondition.mvPolynomialMemSubmodule p K n x f (fun _ => q) hf P fun d hd => ?_
  have h1 : ((d.sum fun _ e => e : ℕ) : ℝ) ≤ D := by exact_mod_cast (le_totalDegree hd).trans hP
  rw [Finsupp.weight_apply]
  calc (d.sum fun _ e => e • q) = ((d.sum fun _ e => e : ℕ) : ℝ) * q := by
        simp [Finsupp.sum, nsmul_eq_mul, Finset.sum_mul]
    _ ≤ D * q := by gcongr

end Laws

theorem derivationEqEval {p : ℕ} [Fact p.Prime] {α β R : Type} [CommRing R]
    (c : α → WittVector p R)
    (z : β → WittVector p R) (f : MvPolynomial (α ⊕ β) ℤ) :
    (derivationInProof_2 c z f).coeff 0 = derivationInProof_2 (fun i => (c i).coeff 0) (fun i => (z i).coeff 0) f := by
  have h : (WittVector.constantCoeff (p := p) (R := R)).comp (derivationInProof_2 c z) =
      derivationInProof_2 (fun i => (c i).coeff 0) (fun i => (z i).coeff 0) :=
    ringHom_ext (fun r => by simp [derivationInProof_2]) fun i => by cases i <;> simp [derivationInProof_2]
  exact DFunLike.congr_fun h f

theorem powBoundInProof_140 {g n : ℕ} (hn : n ≤ g) :
    1 + n * (1 + (g + (1 + g * g))) ≤ (g + 2) ^ 8 ∧ g * (1 + n * (1 + (g + (1 + g * g)))) ≤
        (g + 2) ^ 8 ∧
      n * (g * (1 + n * (1 + (g + (1 + g * g)))) + (g + 2) ^ 3 * (1 + (1 + g * g))) ≤ (g + 2) ^ 8 ∧
      (g + 2) ^ 3 * (1 + (1 + g * g)) ≤ (g + 2) ^ 8 := by
  set M := g + 2 with hM
  have hM2 : 2 ≤ M := by omega
  have hT : 1 + n * (1 + (g + (1 + g * g))) ≤ M ^ 3 := by
    have h1 : n * (1 + (g + (1 + g * g))) ≤ g * (1 + (g + (1 + g * g))) := Nat.mul_le_mul_right _ hn
    have h2 : M ^ 3 = g * (1 + (g + (1 + g * g))) + 1 + (5 * g * g + 10 * g + 7) := by rw [hM]; ring
    omega
  have hB : 1 + (1 + g * g) ≤ M ^ 2 := by
    have h2 : M ^ 2 = 1 + (1 + g * g) + (4 * g + 2) := by rw [hM]; ring
    omega
  have hgT : g * (1 + n * (1 + (g + (1 + g * g)))) ≤ M ^ 4 := by
    calc _ ≤ M * M ^ 3 := Nat.mul_le_mul (by omega) hT
      _ = M ^ 4 := by ring
  have hmono : ∀ a b, a ≤ b → M ^ a ≤ M ^ b := fun a b h => Nat.pow_le_pow_right (by omega) h
  have h5 : M ^ 3 * (1 + (1 + g * g)) ≤ M ^ 5 := by
    calc _ ≤ M ^ 3 * M ^ 2 := Nat.mul_le_mul_left _ hB
      _ = M ^ 5 := by ring
  refine ⟨hT.trans (hmono 3 8 (by norm_num)), hgT.trans (hmono 4 8 (by norm_num)), ?_,
    h5.trans (hmono 5 8 (by norm_num))⟩
  calc _ ≤ M * (M ^ 5 + M ^ 5) := Nat.mul_le_mul (by omega)
        (Nat.add_le_add (hgT.trans (hmono 4 5 (by norm_num))) h5)
    _ ≤ M * (M * M ^ 5) := Nat.mul_le_mul_left _
        (by rw [← two_mul]; exact Nat.mul_le_mul_right _ hM2)
    _ ≤ M ^ 8 := by rw [← mul_assoc, ← pow_two, ← pow_add]; exact hmono _ _ (by norm_num)

end IsUnitOfDvdOneLawsTheory

variable {γ ι ζ φ μ κ : Type} [Fintype ι] [Fintype ζ] [Fintype φ] [Fintype μ] [DecidableEq μ]
  [Nonempty μ]

open IsUnitOfDvdOneLawsTheory in
theorem wittVector_59 (hL : UniformlyEncardCondition.PrimeCharPCondition_2) (𝒜 : MvPolynomialLenData γ ι ζ φ μ κ) (n k g : ℕ) (den cof : μ → _)
    (num : μ → _) (hn : 0 < n) (hP : ∀ j, XIdentityGetCondition (𝒜.valuationIdentity_6 j) (n * k) 0 (den j) (cof j) (num j))
    (hg : n + k + card φ + card μ ≤ g) (hsize : 𝒜.CardNatAbsCondition g)
    (hb : ∀ j, Bounded g (den j) ∧ Bounded g (cof j) ∧ ∀ l, Bounded g (num j l))
    (p : ℕ) [Fact p.Prime] (c' : Option γ → WittVectorSubfieldCarrier p) (c : γ → WittVectorSubfieldCarrier p)
    (hc : ∀ a, c' (some a) = c' none * c a)
    (S : Type) [Field S] [Algebra (PrimeFieldClosure p) S] [CharP S p]
    (X : Option ι ⊕ μ × (φ × Fin 4 ⊕ Fin 2) → WittVector p S)
    (E : WittVector p S) (hE : mvPolynomialWittVector p (PrimeFieldClosure p) X
        (specialize c' (∏ j, rename (algebraMapIdentity_9 j) (den j))) * E = 1) :
    let cS : γ → WittVector p S := fun a => WittVector.map (algebraMap (PrimeFieldClosure p) S) (c a)
    let y : Option (Option ι ⊕ μ × (φ × Fin 4 ⊕ Fin 2)) → WittVector p S := fun o => o.elim E X
    ∃ (t : ι → WittVector p S) (wittVector_116 u : WittVector p S),
      (∀ l, X (.inl (some l)) = X (.inl none) * t l) ∧ derivationInProof_2 cS t 𝒜.D * wittVector_116 = 1 ∧
      u * (WittVector.map (algebraMap (PrimeFieldClosure p) S) (c' none) * X (.inl none)) ^ g = 1 ∧
      (∀ l, UniformlyEncardCondition.OfEquivEquivCondition p (PrimeFieldClosure p) n y (((g + 2) ^ 8 : ℕ) : ℝ) (t l)) ∧
      UniformlyEncardCondition.OfEquivEquivCondition p (PrimeFieldClosure p) n y (((g + 2) ^ 8 : ℕ) : ℝ) wittVector_116 ∧
          UniformlyEncardCondition.OfEquivEquivCondition p (PrimeFieldClosure p) n y (((g + 2) ^ 8 : ℕ) : ℝ) u ∧
      UniformlyEncardCondition.OfEquivEquivCondition p (PrimeFieldClosure p) n y (((g + 2) ^ 8 : ℕ) : ℝ) (derivationInProof_2 cS t 𝒜.D) ∧
      (∀ j f, UniformlyEncardCondition.OfEquivEquivCondition p (PrimeFieldClosure p) n y (((g + 2) ^ 8 : ℕ) : ℝ) (derivationInProof_2 cS t (𝒜.β j f))) ∧
      (∀ j f i, UniformlyEncardCondition.OfEquivEquivCondition p (PrimeFieldClosure p) n y (((g + 2) ^ 8 : ℕ) : ℝ) (derivationInProof_2 cS t (𝒜.z j f i))) ∧
      ∀ j f, ∃ v ∈ UniformlyEncardCondition.submoduleInProof_17 p (PrimeFieldClosure p) n y (((g + 2) ^ 8 : ℕ) : ℝ),
        v * (derivationInProof_2 cS t (𝒜.β j f)).coeff 0 ^ p ^ (n - 1) = 1 := by
  intro cS y
  classical
  have hnle : n ≤ g := by omega
  have hμ : card μ ≤ g := by omega
  set q : ℝ := (p : ℝ) / (p : ℝ) ^ n with circleMapInProof_6
  have hq : 0 ≤ q := by positivity
  set B : ℕ := 1 + g * g with maxInProof_117
  obtain ⟨hWittVectorAlgebraMap, hByIdentity_74⟩ : ∃ f : Option γ → WittVector p S, ∀ o, f o =
      WittVector.map (algebraMap (PrimeFieldClosure p) S) (c' o) :=
    ⟨_, fun _ => rfl⟩
  obtain ⟨wittVectorInl, hEvalAddMonoidHomIdentity⟩ : ∃ f : μ → LeadInlCarrier ι φ → WittVector p S, ∀ j w, f j w =
      X (Sum.map id (fun w => (j, w)) w) :=
    ⟨_, fun _ _ => rfl⟩
  have hx0 : ∀ j, wittVectorInl j (.inl none) = X (.inl none) := fun j => by rw [hEvalAddMonoidHomIdentity]; rfl
  have hxs : ∀ j l, wittVectorInl j (.inl (some l)) = X (.inl (some l)) := fun j l => by rw [hEvalAddMonoidHomIdentity]; rfl
  have hcSImpl : ∀ a, hWittVectorAlgebraMap (some a) = hWittVectorAlgebraMap none * cS a := fun a => by rw [hByIdentity_74, hByIdentity_74, hc a, map_mul]
  have hprodImpl : (∏ j, derivationInProof_2 hWittVectorAlgebraMap (wittVectorInl j) (den j)) * E = 1 := by
    refine Eq.trans ?_ hE
    rw [Arithmetic.V.DegreeOneTransfer.DenCofCondition.derivationIdentity_4, map_prod]
    congr 1
    refine Finset.prod_congr rfl fun j _ => ?_
    simp only [derivationInProof_2, coe_eval₂Hom, eval₂_rename]
    congr 1
    funext a
    rcases a with a | a | a <;> simp [hByIdentity_74, hEvalAddMonoidHomIdentity, algebraMapIdentity_9]
  obtain ⟨zMod_273, univErase_22⟩ : ∃ f : μ → WittVector p S,
      ∀ j, f j = E * ∏ j' ∈ Finset.univ.erase j, derivationInProof_2 hWittVectorAlgebraMap (wittVectorInl j') (den j') := ⟨_, fun _ => rfl⟩
  have hDenEqOne : ∀ j, derivationInProof_2 hWittVectorAlgebraMap (wittVectorInl j) (den j) * zMod_273 j = 1 := fun j => by
    rw [univErase_22]
    refine Eq.trans ?_ hprodImpl
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j)]
    ring
  have hdu : ∀ j, IsUnit (derivationInProof_2 hWittVectorAlgebraMap (wittVectorInl j) (den j)) := fun j => isUnit_of_dvd_one ⟨_, (hDenEqOne j).symm⟩
  obtain ⟨j0Impl⟩ := ‹Nonempty μ›
  obtain ⟨hcu, hxu⟩ := ((hP j0Impl) (WittVector p S) hWittVectorAlgebraMap (wittVectorInl j0Impl)).1 (hdu j0Impl)
  rw [hx0] at hxu
  obtain ⟨ixImpl, hix⟩ := hxu.exists_right_inv
  obtain ⟨t, adicAbvAddLeMax_2⟩ : ∃ f : ι → WittVector p S, ∀ l, f l = X (.inl (some l)) * ixImpl :=
      ⟨_, fun _ => rfl⟩
  have ht : ∀ l, X (.inl (some l)) = X (.inl none) * t l := fun l => by
    rw [adicAbvAddLeMax_2, mul_left_comm, hix, mul_one]
  have oneLeExpExp : ∀ (R : Type) [CommRing R] (c : γ → R) (t : ι → R) j,
      evalDerivation c t 0 (𝒜.valuationIdentity_6 j).W = 0 := by
    intros; simp [MvPolynomialLenData.valuationIdentity_6, evalDerivation]
  have hSpaceHchart_2 : ∀ j (R : Type) [CommRing R] (c' : Option γ → R) (c : γ → R) (x : LeadInlCarrier ι φ → R)
      (t : ι → R),
      (∀ a, c' (some a) = c' none * c a) → (∀ l, x (.inl (some l)) = x (.inl none) * t l) →
      IsUnit (derivationInProof_2 c' x (den j)) → IsUnit (derivationInProof_2 c t 𝒜.D) ∧ ∀ f,
          IsUnit (derivationInProof_2 c t (𝒜.β j f)) := by
    intro j R _ c' c x t hc hx h
    have h1 := (((hP j) R c' x).2 c t 0 hc hx (oneLeExpExp R c t j)).1.1 h
    refine ⟨h1.2.2.1, fun f => ?_⟩
    simpa [MvPolynomialLenData.valuationIdentity_6, evalDerivation] using h1.2.2.2.1 f
  have hxj : ∀ j l, wittVectorInl j (.inl (some l)) = wittVectorInl j (.inl none) * t l := fun j l => by
    rw [hxs, hx0]; exact ht l
  have hValuationEqOne : IsUnit (derivationInProof_2 cS t 𝒜.D) := (hSpaceHchart_2 j0Impl _ hWittVectorAlgebraMap cS (wittVectorInl j0Impl) t hcSImpl (hxj j0Impl) (hdu j0Impl)).1
  obtain ⟨wittVector_116, hWittVectorGt⟩ := hValuationEqOne.exists_right_inv
  have hc0 : (c' none).coeff 0 ≠ 0 := by
    intro h0
    apply (hcu.map (WittVector.constantCoeff (p := p) (R := S))).ne_zero
    change (hWittVectorAlgebraMap none).coeff 0 = 0
    rw [hByIdentity_74, WittVector.map_coeff, h0, map_zero]
  obtain ⟨isIntegrallyClosedMvPolynomial, hic⟩ := (WittVector.isUnit_of_coeff_zero_ne_zero _ hc0).exists_right_inv
  have hWittVectorEqMapMul : hWittVectorAlgebraMap none * WittVector.map (algebraMap (PrimeFieldClosure p) S) isIntegrallyClosedMvPolynomial = 1 := by
    rw [hByIdentity_74, ← map_mul, hic, map_one]
  have hBallMembership_5 : ∀ v, UniformlyEncardCondition.OfEquivEquivCondition p (PrimeFieldClosure p) n y ((1 : ℕ) : ℝ) (X v) := fun v => castOne hL (some v)
  have hESImpl : UniformlyEncardCondition.OfEquivEquivCondition p (PrimeFieldClosure p) n y ((1 : ℕ) : ℝ) E := castOne hL none
  have hSubfieldIdentity_20 : ∀ j, UniformlyEncardCondition.OfEquivEquivCondition p (PrimeFieldClosure p) n y (B : ℝ) (zMod_273 j) := fun j => by
    rw [univErase_22]
    have hf : ∀ j' ∈ Finset.univ.erase j,
        UniformlyEncardCondition.OfEquivEquivCondition p (PrimeFieldClosure p) n y ((g * 1 : ℕ) : ℝ) (derivationInProof_2 hWittVectorAlgebraMap (wittVectorInl j') (den j')) :=
      fun j' _ => elimGt_23 hL hWittVectorAlgebraMap (wittVectorInl j') (fun o => by rw [hByIdentity_74]; exact wittVectorAlgebraMap _ 1)
        (fun w => by rw [hEvalAddMonoidHomIdentity]; exact hBallMembership_5 _) (den j') (hb j').1.1
    refine gcongrInProof_2 hL (lenInProof hL hESImpl (cardMembership_2 hL _ _ hf)) ?_
    have hcard : (Finset.univ.erase j).card ≤ g :=
      Finset.card_erase_le.trans (by rw [Finset.card_univ]; exact hμ)
    rw [mul_one]
    exact Nat.add_le_add_left (Nat.mul_le_mul_right g hcard) 1
  have key : ∀ j (P : MvPolynomial (γ ⊕ ι) ℤ), Bounded g P →
      (∀ (R : Type) [CommRing R] (c' : Option γ → R) (c : γ → R) (x : LeadInlCarrier ι φ → R) (t : ι → R),
        (∀ a, c' (some a) = c' none * c a) → (∀ l, x (.inl (some l)) = x (.inl none) * t l) →
        IsUnit (derivationInProof_2 c' x (den j)) → IsUnit (derivationInProof_2 c t P)) →
      ixImpl.coeff 0 ∈ UniformlyEncardCondition.submoduleInProof_17 p (PrimeFieldClosure p) n y (((g + B : ℕ) : ℝ) * q) ∧
      ∃ b ∈ UniformlyEncardCondition.submoduleInProof_17 p (PrimeFieldClosure p) n y ((((g + 2) ^ 3 * (1 + B) : ℕ) : ℝ) * q),
        (derivationInProof_2 cS t P).coeff 0 * b = 1 := by
    intro j P hPb hAsIdealIff
    obtain ⟨v, w, m, hvImpl, hw, hm, hS⟩ := derivationEqInl_2 (den j) P (hb j).1 hPb
      (fun R _ c' x h => (((hP j) R c' x).1 h).2) hAsIdealIff (fun o => (c' o).coeff 0)
          (fun a => (c a).coeff 0)
      (fun a => by rw [hc a]; exact WittVector.mul_coeff_zero _ _)
    obtain ⟨submoduleInProof_41, hxb⟩ : ∃ f : LeadInlCarrier ι φ → S, ∀ w, f w = (wittVectorInl j w).coeff 0 := ⟨_, fun _ => rfl⟩
    have hden : derivationInProof_2 (fun o => algebraMap (PrimeFieldClosure p) S ((c' o).coeff 0)) submoduleInProof_41 (den j) *
        (zMod_273 j).coeff 0 = 1 := by
      have h1 := congrArg (fun a : WittVector p S => a.coeff 0) (hDenEqOne j)
      simp only [WittVector.mul_coeff_zero, WittVector.one_coeff_zero, derivationEqEval] at h1
      have hCoeffEqPosOfNeZero : (fun i => (hWittVectorAlgebraMap i).coeff 0) = fun o => algebraMap (PrimeFieldClosure p) S ((c' o).coeff 0) :=
        funext fun o => by rw [hByIdentity_74, WittVector.map_coeff]
      have hAbvIdentity_2 : (fun i => (wittVectorInl j i).coeff 0) = submoduleInProof_41 := funext fun w => (hxb w).symm
      rw [hCoeffEqPosOfNeZero, hAbvIdentity_2] at h1
      exact h1
    obtain ⟨h0, h1⟩ := hS S submoduleInProof_41 ((zMod_273 j).coeff 0) hden
    have hSubmoduleIdentity_67 : submoduleInProof_41 (.inl none) * ixImpl.coeff 0 = 1 := by
      have h2 := congrArg (fun a : WittVector p S => a.coeff 0) hix
      simp only [WittVector.mul_coeff_zero, WittVector.one_coeff_zero] at h2
      rw [hxb, hx0]
      exact h2
    have heq : ixImpl.coeff 0 = aeval submoduleInProof_41 v * (zMod_273 j).coeff 0 :=
      mul_left_cancel₀ (left_ne_zero_of_mul_eq_one h0) (hSubmoduleIdentity_67.trans h0.symm)
    have hSubmoduleIdentity_73 : ∀ w, submoduleInProof_41 w ∈ UniformlyEncardCondition.submoduleInProof_17 p (PrimeFieldClosure p) n y (((1 : ℕ) : ℝ) * q) := fun w => by
      rw [hxb, hEvalAddMonoidHomIdentity]; exact coeffMemPow_2 hn (hBallMembership_5 _)
    have hq1Impl : 0 ≤ ((1 : ℕ) : ℝ) * q := mul_nonneg (Nat.cast_nonneg _) hq
    have triMapIntCastEq : (zMod_273 j).coeff 0 ∈ UniformlyEncardCondition.submoduleInProof_17 p (PrimeFieldClosure p) n y ((B : ℝ) * q) :=
        coeffMemPow_2 hn (hSubfieldIdentity_20 j)
    have hvSImpl := aevalMemAdjoin submoduleInProof_41 hq1Impl hSubmoduleIdentity_73 v hvImpl
    constructor
    · rw [heq]
      refine UniformlyEncardCondition.monotoneInProof_3 p (PrimeFieldClosure p) n y (le_of_eq ?_)
          (UniformlyEncardCondition.mulMemAdd p (PrimeFieldClosure p) n y hvSImpl triMapIntCastEq)
      push_cast; ring
    · refine ⟨aeval submoduleInProof_41 w * (zMod_273 j).coeff 0 ^ m, ?_, ?_⟩
      · have hwS := aevalMemAdjoin submoduleInProof_41 hq1Impl hSubmoduleIdentity_73 w hw
        have hem := UniformlyEncardCondition.powMemMul p (PrimeFieldClosure p) n y triMapIntCastEq m
        refine UniformlyEncardCondition.monotoneInProof_3 p (PrimeFieldClosure p) n y ?_ (UniformlyEncardCondition.mulMemAdd p (PrimeFieldClosure p) n y hwS hem)
        have hm' : (m : ℝ) ≤ ((g + 2 : ℕ) : ℝ) ^ 3 := by exact_mod_cast hm
        have hQExpansionIdentity : 0 ≤ (B : ℝ) * q := mul_nonneg (Nat.cast_nonneg _) hq
        have := mul_le_mul_of_nonneg_right hm' hQExpansionIdentity
        push_cast at this ⊢
        nlinarith
      · have ht0Impl : (fun l => (t l).coeff 0) = fun l =>
            submoduleInProof_41 (.inl (some l)) * (aeval submoduleInProof_41 v * (zMod_273 j).coeff 0) := by
          funext l
          rw [adicAbvAddLeMax_2, WittVector.mul_coeff_zero, heq, hxb, hxs]
        have hAlgebraMapDistinct_3 : (fun i => (cS i).coeff 0) = fun a => algebraMap (PrimeFieldClosure p) S ((c a).coeff 0) :=
          funext fun a => WittVector.map_coeff _ _ _
        rw [derivationEqEval, ht0Impl, hAlgebraMapDistinct_3]
        exact h1
  obtain ⟨hKeyHsize_2, -⟩ := key j0Impl 𝒜.D hsize.1 fun R _ c' c x t hc hx h => (hSpaceHchart_2 j0Impl R c' c x t hc hx h).1
  have hSubfieldIdentity_22 : UniformlyEncardCondition.OfEquivEquivCondition p (PrimeFieldClosure p) n y ((n * (1 + (g + B)) : ℕ) : ℝ) ixImpl :=
    subsingletonOrNontrivial_3 hL y (c := 1) (c₀ := g + B) (hBallMembership_5 (.inl none))
        (by rw [mul_div_assoc]; exact hKeyHsize_2) hix
  have htS : ∀ l, UniformlyEncardCondition.OfEquivEquivCondition p (PrimeFieldClosure p) n y ((1 + n * (1 + (g + B)) : ℕ) : ℝ) (t l) := fun l => by
    rw [adicAbvAddLeMax_2]; exact lenInProof hL (hBallMembership_5 _) hSubfieldIdentity_22
  have hAevalEqAlgebraMap_3 : ∀ P : MvPolynomial (γ ⊕ ι) ℤ, P.totalDegree ≤ g →
      UniformlyEncardCondition.OfEquivEquivCondition p (PrimeFieldClosure p) n y ((g * (1 + n * (1 + (g + B))) : ℕ) : ℝ) (derivationInProof_2 cS t P) :=
          fun P hP =>
    elimGt_23 hL cS t (fun a => wittVectorAlgebraMap (c a) _) htS P hP
  obtain ⟨-, derivOfComplex, algebraMapInProof_157, hKeyHsize⟩ := key j0Impl 𝒜.D hsize.1 fun R _ c' c x t hc hx h =>
      (hSpaceHchart_2 j0Impl R c' c x t hc hx h).1
  have hCoeffIdentity_43 : wittVector_116.coeff 0 = derivOfComplex := by
    have h2 := congrArg (fun a : WittVector p S => a.coeff 0) hWittVectorGt
    simp only [WittVector.mul_coeff_zero, WittVector.one_coeff_zero] at h2
    exact mul_left_cancel₀ (left_ne_zero_of_mul_eq_one hKeyHsize) (h2.trans hKeyHsize.symm)
  have hPowIdentity_299 := subsingletonOrNontrivial_3 hL y (c := g * (1 + n * (1 + (g + B))))
      (c₀ := (g + 2) ^ 3 * (1 + B))
    (hAevalEqAlgebraMap_3 𝒜.D hsize.1.1) (by rw [mul_div_assoc, hCoeffIdentity_43]; exact algebraMapInProof_157) hWittVectorGt
  have hbnd := powBoundInProof_140 hnle
  have hpq : (p : ℝ) ^ (n - 1) * q = 1 := by
    rw [circleMapInProof_6, ← mul_div_assoc, ← pow_succ, Nat.sub_add_cancel hn,
      div_self (pow_ne_zero _ (Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero))]
  refine ⟨t, wittVector_116, (WittVector.map (algebraMap (PrimeFieldClosure p) S) isIntegrallyClosedMvPolynomial * ixImpl) ^ g, ht, hWittVectorGt, ?_, fun l => ?_,
      ?_, ?_, ?_,
    fun j f => ?_, fun j f i => ?_, fun j f => ?_⟩
  · have h3 : WittVector.map (algebraMap (PrimeFieldClosure p) S) isIntegrallyClosedMvPolynomial * ixImpl * (hWittVectorAlgebraMap none * X (.inl none)) = 1 := by
      rw [show WittVector.map (algebraMap (PrimeFieldClosure p) S) isIntegrallyClosedMvPolynomial * ixImpl * (hWittVectorAlgebraMap none * X (.inl none)) =
        (hWittVectorAlgebraMap none * WittVector.map (algebraMap (PrimeFieldClosure p) S) isIntegrallyClosedMvPolynomial) * (X (.inl none) * ixImpl) by
          ring, hWittVectorEqMapMul, hix, one_mul]
    rw [← mul_pow, ← hByIdentity_74, h3, one_pow]
  · exact gcongrInProof_2 hL (htS l) hbnd.1
  · exact gcongrInProof_2 hL hPowIdentity_299 hbnd.2.2.1
  · refine gcongrInProof_2 hL (wittVectorSucc hL (lenInProof hL (wittVectorAlgebraMap isIntegrallyClosedMvPolynomial 0) hSubfieldIdentity_22) g) ?_
    rw [zero_add]
    exact (Nat.mul_le_mul_left g (Nat.le_add_left _ 1)).trans hbnd.2.1
  · exact gcongrInProof_2 hL (hAevalEqAlgebraMap_3 𝒜.D hsize.1.1) hbnd.2.1
  · exact gcongrInProof_2 hL (hAevalEqAlgebraMap_3 _ (hsize.2.2.1 j f).1) hbnd.2.1
  · exact gcongrInProof_2 hL (hAevalEqAlgebraMap_3 _ (hsize.2.1 j f i).1) hbnd.2.1
  · obtain ⟨-, b, hbSImpl, hb1⟩ := key j (𝒜.β j f) (hsize.2.2.1 j f)
      fun R _ c' c x t hc hx h => (hSpaceHchart_2 j R c' c x t hc hx h).2 f
    refine ⟨b ^ p ^ (n - 1), ?_, by rw [← mul_pow, mul_comm, hb1, one_pow]⟩
    refine UniformlyEncardCondition.monotoneInProof_3 p (PrimeFieldClosure p) n y ?_ (UniformlyEncardCondition.powMemMul p (PrimeFieldClosure p) n y hbSImpl (p ^ (n - 1)))
    calc (((p ^ (n - 1) : ℕ) : ℝ) * ((((g + 2) ^ 3 * (1 + B) : ℕ) : ℝ) * q))
        = (((g + 2) ^ 3 * (1 + B) : ℕ) : ℝ) * ((p : ℝ) ^ (n - 1) * q) := by push_cast; ring
      _ = (((g + 2) ^ 3 * (1 + B) : ℕ) : ℝ) := by rw [hpq, mul_one]
      _ ≤ (((g + 2) ^ 8 : ℕ) : ℝ) := Nat.cast_le.2 hbnd.2.2.2

end Arithmetic.FixedDegree
