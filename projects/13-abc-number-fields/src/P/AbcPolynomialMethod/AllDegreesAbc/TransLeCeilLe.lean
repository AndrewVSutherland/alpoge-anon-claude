import P.AbcPolynomialMethod.AllDegreesAbc.ArithmeticCondition
import P.AbcPolynomialMethod.WittCoordinatePolynomials.MvPolynomialIffAeval
import P.AbcPolynomialMethod.NumberFieldAtomBounds.MonomialMemSubmoduleDep
import P.AbcPolynomialMethod.DerivativeIdealElimination.GrpOver

section

open scoped BigOperators
noncomputable section
namespace Arithmetic.E.ConstantHAbcStatementCondition
open ArithmeticProofFramework ArithmeticProofFramework.PrimePowerModules.WittCoordinatePolynomials MvPolynomial

private theorem finsuppIdentity_6 {σ τ : Type} (g : σ → τ) (w : τ → ℕ) (a : σ →₀ ℕ) :
    Finsupp.weight w (Finsupp.mapDomain g a) = Finsupp.weight (fun v => w (g v)) a := by
  induction a using Finsupp.induction_linear with
  | zero => simp
  | add a b ha hb => rw [Finsupp.mapDomain_add, map_add, map_add, ha, hb]
  | single u k => rw [Finsupp.mapDomain_single, Finsupp.weight_single, Finsupp.weight_single]

private theorem finsuppIdentity_19 {σ : Type} (c : ℕ) (w : σ → ℕ) (a : σ →₀ ℕ) :
    Finsupp.weight (fun v => c * w v) a = c * Finsupp.weight w a := by
  induction a using Finsupp.induction_linear with
  | zero => simp
  | add a b ha hb => rw [map_add, map_add, ha, hb, mul_add]
  | single u k => rw [Finsupp.weight_single, Finsupp.weight_single, smul_eq_mul, smul_eq_mul]; ring

private theorem finsuppIdentity_9 {σ τ : Type} (f : σ → τ) (e : σ → ℕ) (w : τ → ℕ) (a : σ →₀ ℕ) :
    Finsupp.weight w (FinsuppWeightTheory.up f e a) = Finsupp.weight (fun v => e v * w (f v)) a := by
  induction a using Finsupp.induction_linear with
  | zero => simp
  | add a b ha hb => rw [map_add, map_add, map_add, ha, hb]
  | single u k => rw [FinsuppWeightTheory.finsuppIdentity_26, Finsupp.weight_single, Finsupp.weight_single,
                    smul_eq_mul, smul_eq_mul]; ring

private theorem finsuppBound_3 {σ : Type} {w w' : σ → ℕ} (h : ∀ v, w v ≤ w' v) (a : σ →₀ ℕ) :
    Finsupp.weight w a ≤ Finsupp.weight w' a := by
  induction a using Finsupp.induction_linear with
  | zero => simp
  | add a b ha hb => rw [map_add, map_add]; exact add_le_add ha hb
  | single u k => rw [Finsupp.weight_single, Finsupp.weight_single, smul_eq_mul, smul_eq_mul]; exact
                    Nat.mul_le_mul_left _ (h u)

private theorem monomialMemRestrictSupport {σ K : Type} [CommRing K] {S : Set (σ →₀ ℕ)}
    {m : σ →₀ ℕ} (hm : m ∈ S) (c : K) :
    monomial m c ∈ restrictSupport K S :=
  (mem_restrictSupport_iff _).2 fun x hx => by
    rw [Finset.mem_coe] at hx
    rwa [Finset.mem_singleton.1 (support_monomial_subset hx)]

section grpOver
variable {ι φ : Type} {s : ℕ} (p : ℕ) [Fact p.Prime] {n : ℕ} (hn : 0 < n)

private abbrev depInProof_78 : (ArithmeticCarrier ι φ s →₀ ℕ) →+ ProjectiveVarietiesCondition (fun _ : ArithmeticCarrier ι φ s => n) :=
  FinsuppWeightTheory.up (FinsuppWeightTheory.numberFieldEqOne (dep := fun _ : ArithmeticCarrier ι φ s => n) fun _ => hn) fun _ => p ^ (n - 1)

private theorem depIdentity_4 (K : Type) [Field K] (l : ArithmeticCarrier ι φ s) :
    grpOver p (fun _ : ArithmeticCarrier ι φ s => n) K (X l) =
      X (FinsuppWeightTheory.numberFieldEqOne (dep := fun _ : ArithmeticCarrier ι φ s => n) (fun _ => hn) l) ^ p ^ (n - 1) := by
  rw [grpOver, aeval_X]
  simp only [aevalIdentity, WittVector.coeff_mk, dif_pos hn]
  rfl

private theorem monomialIdentity_28 (K : Type) [Field K] (b : ArithmeticCarrier ι φ s →₀ ℕ) (c : K) :
    grpOver p (fun _ : ArithmeticCarrier ι φ s => n) K (monomial b c) = monomial (depInProof_78 p hn b) c :=
  FinsuppWeightTheory.monomialIdentity_2 (depIdentity_4 p hn K) b c

private theorem castRingHomEqMonomial (K : Type) [Field K] {α : Type} (S : Finset α) (m : α → ArithmeticCarrier ι φ s →₀ ℕ)
    (c : α → ℤ) :
    grpOver p (fun _ : ArithmeticCarrier ι φ s => n) K (map (Int.castRingHom K) (∑ a ∈ S, monomial (m a) (c a))) =
      ∑ a ∈ S, monomial (depInProof_78 p hn (m a)) (Int.castRingHom K (c a)) := by
  rw [map_sum, map_sum]
  exact Finset.sum_congr rfl fun a _ => by rw [map_monomial, monomialIdentity_28]

private theorem renameInl (U : MvPolynomial ι ℤ) :
    rename (Sum.inl : ι → ArithmeticCarrier ι φ s) U =
      ∑ a ∈ U.support, monomial (Finsupp.mapDomain (Sum.inl : ι → ArithmeticCarrier ι φ s) a) (U.coeff a) := by
  conv_lhs => rw [U.as_sum]
  rw [map_sum]
  exact Finset.sum_congr rfl fun a _ => rename_monomial _ _ _

private theorem depInProof_93 (k : ℕ) (τ : ι → ℝ) (a : ι →₀ ℕ) :
    depInProof_3 p n k τ (depInProof_78 (s := s) (φ := φ) p hn (Finsupp.mapDomain Sum.inl a)) =
      p ^ (n - 1) * Finsupp.weight (zilberPinkHeightsIdentity n k τ) a := by
  rw [depInProof_3, finsuppIdentity_9, finsuppIdentity_6, ← finsuppIdentity_19]
  refine congrArg (fun w => Finsupp.weight w a) (funext fun v => ?_)
  simp only [FinsuppWeightTheory.numberFieldEqOne, pow_zero, mul_one]
  rfl

end grpOver

section bGt
variable {ι φ : Type} [Fintype ι] [Fintype φ] {n s k : ℕ} (hn : 0 < n) (τ : ι → ℝ) {p : ℕ}
  [Fact p.Prime]
  {K : Type} [Field K]

private theorem PrimeSubmoduleCondition.supportMonomialIdentity_4 (hHL : PrimeSubmoduleCondition) {N N' : ℕ} {F G : idealMvPowerSeries K (fun _ : ArithmeticCarrier ι φ s => n)}
    (hF : F ∈ submoduleInProof_141 p K n k τ N) (hG : G ∈ submoduleInProof_141 p K n k τ N') :
    supportMonomial p K n k hn τ (N + N') (F * G) = supportMonomial p K n k hn τ N F * supportMonomial p K n k hn τ N' G :=
  (hHL ι φ n s k hn τ p K N N' F G).1 hF hG

private theorem PrimeSubmoduleCondition.supportMonomial_21 (hHL : PrimeSubmoduleCondition) (N : ℕ) :
    supportMonomial (ι := ι) (φ := φ) (s := s) p K n k hn τ N 1 = X (tendstoAtTop n hn) ^ N :=
  (hHL ι φ n s k hn τ p K 0 N 0 0).2.1

private theorem PrimeSubmoduleCondition.supportMonomialIdentity_2 (hHL : PrimeSubmoduleCondition) (N : ℕ) (F G : idealMvPowerSeries K (fun _ : ArithmeticCarrier ι φ s => n)) :
    supportMonomial p K n k hn τ N (F + G) = supportMonomial p K n k hn τ N F + supportMonomial p K n k hn τ N G :=
  (hHL ι φ n s k hn τ p K N N F G).2.2.1

private theorem PrimeSubmoduleCondition.supportMonomialMemSubmoduleDep (hHL : PrimeSubmoduleCondition) (N : ℕ)
    {F : idealMvPowerSeries K (fun _ : ArithmeticCarrier ι φ s => n)} {d : ℝ}
    (hF : F ∈ submoduleDep p _ K 1 d) : supportMonomial p K n k hn τ N F ∈ submoduleDep p _ K 1 (d + N / (p : ℝ) ^ (n - 1)) :=
  (hHL ι φ n s k hn τ p K N N F F).2.2.2.2.2.1 d hF

include hn in
private theorem PrimeSubmoduleCondition.submoduleDepIffSubmodule (hHL : PrimeSubmoduleCondition) (E : ℕ) (F : idealMvPowerSeries K (fun _ : ArithmeticCarrier ι φ s => n)) :
    F ∈ submoduleDep p _ K (inlInr_3 n k τ) E ↔ F ∈ submoduleInProof_141 p K n k τ (p ^ (n - 1) * E) :=
  (hHL ι φ n s k hn τ p K 0 0 F F).2.2.2.2.2.2.2.1 E

private theorem monomialIdentity_3 (N : ℕ) (m : ProjectiveVarietiesCondition (fun _ : ArithmeticCarrier ι φ s => n)) (c : K) :
    supportMonomial p K n k hn τ N (monomial m c) = monomial
        (m + Finsupp.single (tendstoAtTop n hn) (N - depInProof_3 p n k τ m)) c := by
  classical
  by_cases hc : c = 0
  · simp [supportMonomial, hc]
  · rw [supportMonomial, support_monomial, if_neg hc, Finset.sum_singleton, coeff_monomial, if_pos rfl]

private theorem PrimeSubmoduleCondition.sumIdentity_147 (hHL : PrimeSubmoduleCondition) (N : ℕ) {α : Type} (S : Finset α)
    (F : α → idealMvPowerSeries K (fun _ : ArithmeticCarrier ι φ s => n)) :
    supportMonomial p K n k hn τ N (∑ a ∈ S, F a) = ∑ a ∈ S, supportMonomial p K n k hn τ N (F a) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp [supportMonomial]
  | insert a S ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, hHL.supportMonomialIdentity_2 hn τ, ih]

private theorem PrimeSubmoduleCondition.powIdentity_349 (hHL : PrimeSubmoduleCondition) {B : idealMvPowerSeries K (fun _ : ArithmeticCarrier ι φ s => n)} {E : ℕ}
    (hB : B ∈ submoduleDep p _ K (inlInr_3 n k τ) E) (m : ℕ) :
    supportMonomial p K n k hn τ (p ^ (n - 1) * (m * E)) (B ^ m) = supportMonomial p K n k hn τ (p ^ (n - 1) * E) B ^ m := by
  induction m with
  | zero => rw [zero_mul, mul_zero, pow_zero, pow_zero, hHL.supportMonomial_21 hn τ, pow_zero]
  | succ m ih =>
    have hMatrixBound_2 : B ^ m ∈ submoduleInProof_141 p K n k τ (p ^ (n - 1) * (m * E)) := by
      have h := powMemDep hB m
      rw [← Nat.cast_mul] at h
      exact (hHL.submoduleDepIffSubmodule hn τ _ _).1 h
    have hLogBound_49 : B ∈ submoduleInProof_141 p K n k τ (p ^ (n - 1) * E) := (hHL.submoduleDepIffSubmodule hn τ _ _).1 hB
    rw [pow_succ, pow_succ, ← ih, ← hHL.supportMonomialIdentity_4 hn τ hMatrixBound_2 hLogBound_49]
    congr 1
    ring

end bGt

section hom
variable {ι φ : Type} [Fintype ι] [Fintype φ] {n s k : ℕ} (hn : 0 < n) (τ : ι → ℝ) (p : ℕ)
  [Fact p.Prime]

private theorem PrimeSubmoduleCondition.castRingHomIdentity_14 (hHL : PrimeSubmoduleCondition) (U : MvPolynomial ι ℤ) :
    supportMonomial p (ResidueGeometry.PrimeFieldClosure p) n k hn τ (p ^ (n - 1) * supportSup (zilberPinkHeightsIdentity n k τ) U)
        (grpOver p _ (ResidueGeometry.PrimeFieldClosure p) (map (Int.castRingHom _) (rename (Sum.inl : ι → ArithmeticCarrier ι φ s) U))) =
      grpOver p _ (ResidueGeometry.PrimeFieldClosure p) (map (Int.castRingHom _)
              (hom (s := s) (φ := φ) (zilberPinkHeightsIdentity n k τ) (supportSup (zilberPinkHeightsIdentity n k τ) U) U)) := by
  rw [renameInl, hom, castRingHomEqMonomial p hn, castRingHomEqMonomial p hn, hHL.sumIdentity_147 hn τ]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [monomialIdentity_3, depInProof_93, map_add, FinsuppWeightTheory.finsuppIdentity_26, ← mul_tsub]
  rfl

include hn in
private theorem powMembership_27 (U : MvPolynomial ι ℤ) :
    grpOver p _ (ResidueGeometry.PrimeFieldClosure p) (map (Int.castRingHom _) (rename (Sum.inl : ι → ArithmeticCarrier ι φ s) U)) ∈
      submoduleInProof_141 p (ResidueGeometry.PrimeFieldClosure p) n k τ (p ^ (n - 1) * supportSup (zilberPinkHeightsIdentity n k τ) U) := by
  rw [renameInl, castRingHomEqMonomial p hn]
  refine Submodule.sum_mem _ fun a ha => monomialMemRestrictSupport ?_ _
  show depInProof_3 p n k τ _ ≤ _
  rw [depInProof_93]
  exact Nat.mul_le_mul_left _ (Finset.le_sup (f := fun a => Finsupp.weight (zilberPinkHeightsIdentity n k τ) a) ha)

include hn in
private theorem castRingHomRename {d : ℕ} (U : MvPolynomial ι ℤ) (hU : U.totalDegree ≤ d) :
    grpOver p _ (ResidueGeometry.PrimeFieldClosure p) (map (Int.castRingHom _) (rename (Sum.inl : ι → ArithmeticCarrier ι φ s) U)) ∈
      submoduleDep p (fun _ : ArithmeticCarrier ι φ s => n) (ResidueGeometry.PrimeFieldClosure p) 1 d := by
  rw [renameInl, castRingHomEqMonomial p hn]
  refine Submodule.sum_mem _ fun a ha => monomialMemRestrictSupport ?_ _
  show asIdealEqP p 1 _ ≤ (d : ℝ)
  rw [FinsuppWeightTheory.depFinsupp (fun _ => hn), finsuppIdentity_6]
  have h1 : Finsupp.weight (fun _ : ι => (1 : ℕ)) a ≤ d := by
    rw [← DFunLike.congr_fun Finsupp.degree_eq_weight_one a]
    exact (le_totalDegree ha).trans hU
  exact_mod_cast h1

end hom

private theorem addBound_255 {n k G c0 supportSup : ℕ} (hk : 1 ≤ k) (hnk : n ≤ k) (hG : G ≤ k)
    (hc0 : c0 = (n + 1) * k ^ 2)
    (hSupportSupLeMul : supportSup ≤ c0 * k) :
    G * supportSup + c0 * k + n * k ≤ arithmeticInProof_29 n k ∧ G * k + 2 * G + n * k ≤ arithmeticInProof_29 n k := by
  have hE : arithmeticInProof_29 n k = 12 * (c0 * k ^ 3) := by rw [arithmeticInProof_29, mvPolynomialSupport, hc0]; ring
  have hk3 : k ≤ k ^ 3 := by
    calc k = k ^ 1 := (pow_one k).symm
      _ ≤ k ^ 3 := Nat.pow_le_pow_right hk (by norm_num)
  have hk2Impl : k ^ 2 ≤ c0 := by rw [hc0]; exact Nat.le_mul_of_pos_left _ (Nat.succ_pos n)
  have hkkImpl : k ≤ k ^ 2 := by
    calc k = k ^ 1 := (pow_one k).symm
      _ ≤ k ^ 2 := Nat.pow_le_pow_right hk (by norm_num)
  have e1 : G * supportSup ≤ c0 * k ^ 3 :=
    calc G * supportSup ≤ k * (c0 * k) := Nat.mul_le_mul hG hSupportSupLeMul
      _ = c0 * k ^ 2 := by ring
      _ ≤ c0 * k ^ 3 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hk (by norm_num))
  have e2 : c0 * k ≤ c0 * k ^ 3 := Nat.mul_le_mul_left _ hk3
  have e3Impl : k ^ 2 ≤ c0 * k ^ 3 :=
    calc k ^ 2 ≤ c0 := hk2Impl
      _ = c0 * 1 := (mul_one c0).symm
      _ ≤ c0 * k ^ 3 := Nat.mul_le_mul_left _ (Nat.one_le_pow _ _ hk)
  have e4 : n * k ≤ k ^ 2 := by rw [sq]; exact Nat.mul_le_mul_right _ hnk
  have e5 : G * k ≤ k ^ 2 := by rw [sq]; exact Nat.mul_le_mul_right _ hG
  constructor <;> omega

theorem transLeCeilLe : LangCondition_2 := by
  intro hHL hPL hBC ι κ φ _ _ _ n s k hn hnk τ ρ u g p _ hτ j hj f hdegImpl hg A hA
  classical
  have hk : 1 ≤ k := hn.trans_le hnk
  obtain ⟨c0, hc0⟩ : ∃ c0, c0 = (n + 1) * k ^ 2 := ⟨_, rfl⟩
  have realInProof_51 : ∀ l, zilberPinkHeightsIdentity n k τ l ≤ c0 := fun l => by
    rw [zilberPinkHeightsIdentity, Nat.ceil_le, hc0, mvPolynomialSupport]
    push_cast
    have h := mul_le_mul_of_nonneg_left (hτ l).2
        (by positivity : (0 : ℝ) ≤ 4 * ((n : ℝ) + 1) * (k : ℝ) ^ 2)
    linarith
  have hSupportSupLeMul : supportSup (zilberPinkHeightsIdentity n k τ) (u j f) ≤ c0 * k := by
    unfold supportSup
    refine Finset.sup_le fun a ha => ?_
    have h1 : Finsupp.weight (fun _ : ι => (1 : ℕ)) a ≤ k := by
      rw [← DFunLike.congr_fun Finsupp.degree_eq_weight_one a]
      exact (le_totalDegree ha).trans hdegImpl
    calc Finsupp.weight (zilberPinkHeightsIdentity n k τ) a ≤ Finsupp.weight (fun _ => c0 * 1) a :=
          finsuppBound_3 (fun l => by rw [mul_one]; exact realInProof_51 l) a
      _ = c0 * Finsupp.weight (fun _ : ι => (1 : ℕ)) a := finsuppIdentity_19 c0 (fun _ => 1) a
      _ ≤ c0 * k := Nat.mul_le_mul_left _ h1
  obtain ⟨hNumIdentity, hCardEqBy_25⟩ := addBound_255 hk hnk hg hc0 hSupportSupLeMul
  have hGE : g j f * supportSup (zilberPinkHeightsIdentity n k τ) (u j f) ≤ arithmeticInProof_29 n k := by omega
  have hk0Impl : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  obtain ⟨-, -, hdimLe, modularGroup⟩ := hPL ι φ n s k hn τ p (ResidueGeometry.PrimeFieldClosure p) A
  have hSubmoduleDepEqBy : A ∈ submoduleDep p _ (ResidueGeometry.PrimeFieldClosure p) (fun l => (zilberPinkHeightsIdentity n k τ l : ℝ)) ((c0 : ℝ) * k) := by
    refine SupportMonomialSubsetWeightTheory.qMemDep_2 (ω' := fun _ => (c0 : ℝ))
        (fun l => by exact_mod_cast realInProof_51 l) le_rfl ?_
    refine depIffSupport.2 fun a ha => ?_
    rw [SupportMonomialSubsetWeightTheory.mulIdentity_103]
    exact mul_le_mul_of_nonneg_left (depIffSupport.1 hA a ha) (Nat.cast_nonneg _)
  obtain ⟨hφA, hHdimLe⟩ := hdimLe k ((c0 : ℝ) * k) hA hSubmoduleDepEqBy
  have hφ : aevalIdentityInl_3 (s := s) (φ := φ) p (ResidueGeometry.PrimeFieldClosure p) n k τ (subfieldInProof_33 p n u g j f * A) =
      grpOver p _ (ResidueGeometry.PrimeFieldClosure p) (map (Int.castRingHom _)
              (rename (Sum.inl : ι → ArithmeticCarrier ι φ s) (u j f))) ^ g j f *
        aevalIdentityInl_3 (s := s) (φ := φ) p (ResidueGeometry.PrimeFieldClosure p) n k τ A := by
    rw [map_mul, show subfieldInProof_33 p n u g j f =
        grpOver p _ _ (map (Int.castRingHom _) (u j f)) ^ g j f from rfl, map_pow, modularGroup]
  have hLogBound_49 := powMembership_27 (φ := φ) (s := s) (k := k) hn τ p (u j f)
  have hWeightSingle := (hHL.submoduleDepIffSubmodule hn τ _ _).2 hLogBound_49
  refine ⟨?_, ?_⟩
  · rw [hφ]
    refine SupportMonomialSubsetWeightTheory.qMemDep_2 (fun _ => le_rfl) ?_ (mulMemDep (powMemDep hWeightSingle (g j f)) hφA)
    have h := (Nat.cast_le (α := ℝ)).2 hNumIdentity
    push_cast at h
    linarith
  have hA2 : aevalIdentityInl_3 (s := s) (φ := φ) p (ResidueGeometry.PrimeFieldClosure p) n k τ A ∈
      submoduleDep p _ (ResidueGeometry.PrimeFieldClosure p) (inlInr_3 n k τ)
              ((arithmeticInProof_29 n k - g j f * supportSup (zilberPinkHeightsIdentity n k τ) (u j f) : ℕ) : ℝ) := by
    refine SupportMonomialSubsetWeightTheory.qMemDep_2 (fun _ => le_rfl) ?_ hφA
    have h := (Nat.cast_le (α := ℝ)).2 hNumIdentity
    rw [Nat.cast_sub hGE]
    push_cast at h ⊢
    linarith
  have hMem_22 := (hHL.submoduleDepIffSubmodule hn τ _ _).1 hA2
  have hPowMembership_2 : grpOver p _ (ResidueGeometry.PrimeFieldClosure p) (map (Int.castRingHom _)
      (rename (Sum.inl : ι → ArithmeticCarrier ι φ s) (u j f))) ^ g j f ∈
      submoduleInProof_141 p (ResidueGeometry.PrimeFieldClosure p) n k τ (p ^ (n - 1) * (g j f * supportSup (zilberPinkHeightsIdentity n k τ) (u j f))) := by
    have h := powMemDep hWeightSingle (g j f)
    rw [← Nat.cast_mul] at h
    exact (hHL.submoduleDepIffSubmodule hn τ _ _).1 h
  have hsplit := hHL.supportMonomialIdentity_4 hn τ hPowMembership_2 hMem_22
  rw [← mul_add, Nat.add_sub_cancel' hGE] at hsplit
  rw [hφ, show supportMonomial_2 p (ResidueGeometry.PrimeFieldClosure p) n k hn τ (arithmeticInProof_29 n k) =
      supportMonomial p (ResidueGeometry.PrimeFieldClosure p) n k hn τ (p ^ (n - 1) * arithmeticInProof_29 n k) from rfl,
    hsplit, hHL.powIdentity_349 hn τ hWeightSingle, hHL.castRingHomIdentity_14 hn τ p]
  have hp0 : ((p : ℝ) ^ (n - 1)) ≠ 0 := pow_ne_zero _
      (Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero)
  have hdivImpl : ∀ m : ℕ, ((p ^ (n - 1) * m : ℕ) : ℝ) / (p : ℝ) ^ (n - 1) = m := fun m => by
    rw [Nat.cast_mul, Nat.cast_pow, mul_div_cancel_left₀ _ hp0]
  have hH := hHL.supportMonomialMemSubmoduleDep (k := k) hn τ
      (p ^ (n - 1) * (arithmeticInProof_29 n k - g j f * supportSup (zilberPinkHeightsIdentity n k τ) (u j f))) hHdimLe
  rw [hdivImpl] at hH
  have hHahnSeriesIdentity := hHL.supportMonomialMemSubmoduleDep (k := k) hn τ (p ^ (n - 1) * supportSup (zilberPinkHeightsIdentity n k τ) (u j f))
    (castRingHomRename (φ := φ) (s := s) hn p (u j f) hdegImpl)
  rw [hdivImpl, hHL.castRingHomIdentity_14 hn τ p] at hHahnSeriesIdentity
  have hX1 : ∀ l : ArithmeticCarrier ι φ s, grpOver p (fun _ : ArithmeticCarrier ι φ s => n) (ResidueGeometry.PrimeFieldClosure p) (X l) ∈
      submoduleDep p (fun _ : ArithmeticCarrier ι φ s => n) (ResidueGeometry.PrimeFieldClosure p) 1 1 := fun l => by
    have h := grpOverMemSubmoduleDep (p := p) (dep := fun _ : ArithmeticCarrier ι φ s => n) (fun _ => hn)
        (isHomogeneous_X (ResidueGeometry.PrimeFieldClosure p) l)
    rw [Nat.cast_one] at h
    exact SupportMonomialSubsetWeightTheory.qMemSubmoduleDep h
  obtain ⟨hbc1, hbc2⟩ := hBC ι κ φ n s k hn hk τ ρ u p (Sum.inr ((⟨j, hj⟩, f), 0))
  have hInrIdentity_3 : mvPolynomialInProof_53 n k τ ρ u (Sum.inr ((⟨j, hj⟩, f), (0 : Fin 2))) =
      hom (s := s) (φ := φ) (zilberPinkHeightsIdentity n k τ) (supportSup (zilberPinkHeightsIdentity n k τ) (u j f)) (u j f) - X (inrInProof ⟨j, hj⟩ f 0) * X
          (inrInProof ⟨j, hj⟩ f 1) := rfl
  rw [hbc1, hInrIdentity_3] at hbc2
  simp only [map_sub, map_mul, map_X] at hbc2
  have hSubfieldEqGrpOver_2 : subfieldInProof_30 (s := s) p n g j f =
      grpOver p _ (ResidueGeometry.PrimeFieldClosure p) (X (inrInProof (φ := φ) (ι := ι) ⟨j, hj⟩ f 0)) ^ g j f := by
    simp only [subfieldInProof_30, inrAevalIff, dif_pos hj, map_X]
  rw [hSubfieldEqGrpOver_2]
  generalize grpOver p _ (ResidueGeometry.PrimeFieldClosure p) (map (Int.castRingHom _)
    (hom (s := s) (φ := φ) (zilberPinkHeightsIdentity n k τ) (supportSup (zilberPinkHeightsIdentity n k τ) (u j f)) (u j f))) = Y at hHahnSeriesIdentity hbc2 ⊢
  generalize supportMonomial p (ResidueGeometry.PrimeFieldClosure p) n k hn τ
      (p ^ (n - 1) * (arithmeticInProof_29 n k - g j f * supportSup (zilberPinkHeightsIdentity n k τ) (u j f)))
    (aevalIdentityInl_3 (s := s) (φ := φ) p (ResidueGeometry.PrimeFieldClosure p) n k τ A) = H at hH ⊢
  have hv1 := hX1 (inrInProof ⟨j, hj⟩ f 0)
  have he1 := hX1 (inrInProof ⟨j, hj⟩ f 1)
  generalize grpOver p _ (ResidueGeometry.PrimeFieldClosure p) (X (inrInProof (φ := φ) (ι := ι) ⟨j, hj⟩ f 0)) = bv at hv1 hbc2 ⊢
  generalize grpOver p _ (ResidueGeometry.PrimeFieldClosure p) (X (inrInProof (φ := φ) (ι := ι) ⟨j, hj⟩ f 1)) = powBoundCastInjective at he1 hbc2 ⊢
  have hD0 : (0 : ℝ) ≤ k + supportSup (zilberPinkHeightsIdentity n k τ) (u j f) + 2 := by positivity
  have hYEqMul := SupportMonomialSubsetWeightTheory.qMemDep_2 (fun _ => le_rfl) (by linarith) hHahnSeriesIdentity
      (γ' := k + supportSup (zilberPinkHeightsIdentity n k τ) (u j f) + 2)
  have hxD := SupportMonomialSubsetWeightTheory.qMemDep_2 (fun _ => le_rfl)
    (by linarith [Nat.cast_nonneg (α := ℝ) (supportSup (zilberPinkHeightsIdentity n k τ) (u j f))]) (mulMemDep hv1 he1)
    (γ' := k + supportSup (zilberPinkHeightsIdentity n k τ) (u j f) + 2)
  have hQ : (∑ i ∈ Finset.range (g j f), Y ^ i * (bv * powBoundCastInjective) ^ (g j f - 1 - i)) ∈
      submoduleDep p _ (ResidueGeometry.PrimeFieldClosure p) 1 (g j f * (k + supportSup (zilberPinkHeightsIdentity n k τ) (u j f) + 2)) := by
    refine Submodule.sum_mem _ fun i hi => ?_
    have hi' : i + (g j f - 1 - i) ≤ g j f := by have := Finset.mem_range.1 hi; omega
    refine SupportMonomialSubsetWeightTheory.qMemDep_2 (fun _ => le_rfl) ?_ (mulMemDep (powMemDep hYEqMul i) (powMemDep hxD _))
    rw [← add_mul]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast hi') hD0
  have hgeom := geom_sum₂_mul Y (bv * powBoundCastInjective) (g j f)
  have heq : Y ^ g j f * H = bv ^ g j f * (powBoundCastInjective ^ g j f * H) +
      (Y - bv * powBoundCastInjective) * ((∑ i ∈ Finset.range (g j f), Y ^ i * (bv * powBoundCastInjective) ^ (g j f - 1 - i)) * H) := by
    linear_combination (-H) * hgeom
  have hcs : ((arithmeticInProof_29 n k - g j f * supportSup (zilberPinkHeightsIdentity n k τ) (u j f) : ℕ) : ℝ) =
      arithmeticInProof_29 n k - (g j f : ℝ) * supportSup (zilberPinkHeightsIdentity n k τ) (u j f) := by rw [Nat.cast_sub hGE, Nat.cast_mul]
  have h2 := (Nat.cast_le (α := ℝ)).2 hCardEqBy_25
  push_cast at h2
  have hgk : (0 : ℝ) ≤ (g j f : ℝ) * k := by positivity
  have hgEImpl : (0 : ℝ) ≤ (g j f : ℝ) * supportSup (zilberPinkHeightsIdentity n k τ) (u j f) := by positivity
  rw [heq]
  refine add_mem (Submodule.mul_mem_mul (Submodule.mem_sup_left
      (Submodule.mem_span_singleton_self _)) ?_)
    (Submodule.mul_mem_mul (Submodule.mem_sup_right hbc2) ?_)
  · refine SupportMonomialSubsetWeightTheory.qMemDep_2 (fun _ => le_rfl) ?_ (mulMemDep (powMemDep he1 _) hH)
    rw [hcs]
    linarith [Nat.cast_nonneg (α := ℝ) (g j f)]
  · refine SupportMonomialSubsetWeightTheory.qMemDep_2 (fun _ => le_rfl) ?_ (mulMemDep hQ hH)
    rw [hcs]
    linarith

end Arithmetic.E.ConstantHAbcStatementCondition

end

end

section

open scoped BigOperators
noncomputable section
namespace Arithmetic.E.ConstantHAbcStatementCondition
open ArithmeticProofFramework ArithmeticProofFramework.PrimePowerModules.WittCoordinatePolynomials MvPolynomial

theorem powIdentity_307 (k i : ℕ) :
    (-1 : ℤ) ^ (i + 1) * ((k + 1 + (i + 1) - 1).choose (i + 1) : ℤ) + (-1) ^ i *
        ((k + 1 + i - 1).choose i : ℤ) =
      (-1) ^ (i + 1) * ((k + (i + 1) - 1).choose (i + 1) : ℤ) := by
  have h1 : k + 1 + (i + 1) - 1 = (k + i) + 1 := by omega
  have h2 : k + 1 + i - 1 = k + i := by omega
  have h3 : k + (i + 1) - 1 = k + i := by omega
  rw [h1, h2, h3, Nat.choose_succ_succ, pow_succ]
  push_cast
  ring

theorem rangeIdentity_84 {R : Type*} [CommRing R] (x : R) (m : ℕ) (hx : x ^ (m + 1) = 0)
    (a b : ℕ → ℤ) (h0 : a 0 = b 0) (h : ∀ i, a (i + 1) + a i = b (i + 1)) :
    (∑ i ∈ Finset.range (m + 1), (a i : R) * x ^ i) * (1 + x) =
      ∑ i ∈ Finset.range (m + 1), (b i : R) * x ^ i := by
  have e1 : (∑ i ∈ Finset.range (m + 1), (a i : R) * x ^ i) * x =
      ∑ i ∈ Finset.range m, (a i : R) * x ^ (i + 1) := by
    rw [Finset.sum_mul, Finset.sum_range_succ, mul_assoc, ← pow_succ, hx, mul_zero, add_zero]
    exact Finset.sum_congr rfl fun i _ => by rw [mul_assoc, ← pow_succ]
  rw [mul_add, mul_one, e1, Finset.sum_range_succ' (fun i => (a i : R) * x ^ i),
    Finset.sum_range_succ' (fun i => (b i : R) * x ^ i), ← h0]
  simp only [← h, Int.cast_add, add_mul, Finset.sum_add_distrib]
  ring

theorem coeffEqZero_17 {p : ℕ} [Fact p.Prime] {S : Type*} [CommRing S] [CharP S p]
    (x : WittVector p S)
    (hx : x.coeff 0 = 0) (m : ℕ) : ∀ j < m, (x ^ m).coeff j = 0 := by
  induction m with
  | zero => intro j hj; omega
  | succ m ih =>
    intro j hj
    set y := x ^ m with hy
    have e1 := WittVector.eq_iterate_verschiebung ih
    have e2 : x = (⇑(WittVector.verschiebung (p := p) (R := S)))^[1] (x.shift 1) :=
      WittVector.eq_iterate_verschiebung fun i hi => by
        obtain rfl : i = 0 := by omega
        exact hx
    rw [pow_succ, ← hy, e1, e2, WittVector.iterate_verschiebung_mul]
    exact WittVector.iterate_verschiebung_coeff_eq_zero _ hj

section
variable {ι φ : Type} {s : ℕ}

theorem inrInl_22 (p : ℕ) [Fact p.Prime] (K : Type) [Field K] (n : ℕ) (l : ι) :
    inrInl_8 (ι := ι) (φ := φ) (s := s) p K n (Sum.inl l) =
        aevalIdentity p (fun _ : ArithmeticCarrier ι φ s => n) K (Sum.inl l) := rfl

theorem inrInl_23 (p : ℕ) [Fact p.Prime] (K : Type) [Field K] (n : ℕ) :
    inrInl_8 (ι := ι) (φ := φ) (s := s) p K n aevalIff_5 = 1 + wittVector_26 p K n := rfl

theorem inrInl_25 (p : ℕ) [Fact p.Prime] (K : Type) [Field K] (n : ℕ) (q : (Fin s × φ) × Fin 4) :
    inrInl_8 (ι := ι) (φ := φ) (s := s) p K n (Sum.inr (Sum.inr q)) =
      aevalIdentity p (fun _ : ArithmeticCarrier ι φ s => n) K (Sum.inr (Sum.inr q)) := rfl

theorem aevalXIfPos (K : Type) [Field K] (n : ℕ) (hn : 0 < n) :
    pNeTotalDegree (ι := ι) (φ := φ) (s := s) K n hn (X (tendstoAtTop n hn)) = 1 := by
  rw [pNeTotalDegree]
  refine (aeval_X _ _).trans ?_
  exact if_pos rfl

theorem aevalXIfNegEq (K : Type) [Field K] (n : ℕ) (hn : 0 < n) (v : elimInr (fun _ : ArithmeticCarrier ι φ s => n))
    (hvImpl : v ≠ tendstoAtTop n hn) : pNeTotalDegree K n hn (X v) = X v := by
  rw [pNeTotalDegree]
  refine (aeval_X _ _).trans ?_
  exact if_neg hvImpl

theorem wittVector_58 (p : ℕ) [Fact p.Prime] (K : Type) [CommRing K] (n : ℕ) :
    (wittVector_26 (ι := ι) (φ := φ) (s := s) p K n).coeff 0 = 0 := by
  simp [wittVector_26]

theorem wittVectorTruncate_2 (p : ℕ) [Fact p.Prime] (n : ℕ) (hn : 0 < n) (kkImpl : ℕ) :
    WittVector.truncate n (wittVector_5 (ι := ι) (φ := φ) (s := s) p (ResidueGeometry.PrimeFieldClosure p) n kkImpl) *
      WittVector.truncate n (1 + wittVector_26 (ι := ι) (φ := φ) (s := s) p (ResidueGeometry.PrimeFieldClosure p) n) ^ kkImpl = 1 := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  set N := WittVector.truncate (m + 1) (wittVector_26 (ι := ι) (φ := φ) (s := s) p (ResidueGeometry.PrimeFieldClosure p)
      (m + 1)) with hXIdentity_2
  have hN : N ^ (m + 1) = 0 := by
    rw [hXIdentity_2, ← map_pow]
    refine TruncatedWittVector.ext fun i => ?_
    rw [WittVector.coeff_truncate, coeffEqZero_17 _ (wittVector_58 p _ _) (m + 1) i i.isLt]
    simp
  have hB : ∀ kkImpl, WittVector.truncate (m + 1)
      (wittVector_5 (ι := ι) (φ := φ) (s := s) p (ResidueGeometry.PrimeFieldClosure p) (m + 1) kkImpl) =
      ∑ i ∈ Finset.range (m + 1), ((((-1 : ℤ) ^ i * ((kkImpl + i - 1).choose i : ℤ) : ℤ)) :
        TruncatedWittVector p (m + 1) _) * N ^ i := by
    intro kkImpl
    simp only [wittVector_5, map_sum, map_mul, map_intCast, map_pow, hXIdentity_2]
  rw [map_add, map_one, ← hXIdentity_2]
  induction kkImpl with
  | zero =>
    rw [hB, pow_zero, mul_one, Finset.sum_range_succ']
    simp
  | succ kkImpl ih =>
    rw [hB] at ih ⊢
    have step := rangeIdentity_84 N m hN
        (fun i => (-1 : ℤ) ^ i * ((kkImpl + 1 + i - 1).choose i : ℤ))
      (fun i => (-1 : ℤ) ^ i * ((kkImpl + i - 1).choose i : ℤ)) (by simp) (fun i => powIdentity_307 kkImpl i)
    beta_reduce at step
    rw [pow_succ, mul_comm ((1 + N) ^ kkImpl), ← mul_assoc, step, ih]

end

end Arithmetic.E.ConstantHAbcStatementCondition

end

end
