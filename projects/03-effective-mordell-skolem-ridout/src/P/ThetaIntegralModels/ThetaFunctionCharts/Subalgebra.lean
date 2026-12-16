module
public import P.ThetaIntegralModels.ThetaFunctionCharts.DerivEqVolume
public import P.ThetaIntegralModels.ThetaFunctionCharts.SubalgebraOpens
public import P.ThetaIntegralModels.ThetaFunctionCharts.SubalgebraOpensDistinct
public import P.ThetaIntegralModels.ThetaFunctionCharts.GenEqAlgebraMap
public import P.ThetaIntegralModels.ThetaFunctionCharts.IdealEqTop
public import P.ThetaIntegralModels.ThetaFunctionCharts.HtSumInsert

@[expose] public section

noncomputable section

namespace Arithmetic.AbelianHeights

open Matrix Complex

variable {g : ℕ}

open Arithmetic.MatrixConditionSubmonoidSingleData Arithmetic.CharZeroOpensCondition

abbrev fractionRingSubalgebraOpens_2 (g : ℕ) := FractionRing (subalgebraOpens g)

abbrev toAlgebraInProof_6 (g : ℕ) : Algebra (fractionRingSubalgebraOpens_2 g) (SubalgebraOpensCarrier g) := (fractionRingSubalgebraOpens g).toAlgebra

abbrev toAlgebraToModule (g : ℕ) : Module (fractionRingSubalgebraOpens_2 g) (SubalgebraOpensCarrier g) := (toAlgebraInProof_6 g).toModule

abbrev sMul_2 (g : ℕ) : SMul (fractionRingSubalgebraOpens_2 g) (SubalgebraOpensCarrier g) := (toAlgebraInProof_6 g).toSMul

attribute [local instance 2000] toAlgebraInProof_6 toAlgebraToModule sMul_2

theorem mulIdentity_1220 (z : fractionRingSubalgebraOpens_2 g) (x : SubalgebraOpensCarrier g) : z • x = fractionRingSubalgebraOpens g z * x := rfl

theorem InjectiveInjectiveAlgebraMapMinor.algebraMapMembership_40 {M c : ℕ} {B : Type} [CommRing B] [Algebra B (SubalgebraOpensCarrier g)]
    (T : InjectiveInjectiveAlgebraMapMinor g M c B) (b : B) : algebraMap B (SubalgebraOpensCarrier g) b ∈ subfieldInProof_86 g := by
  obtain ⟨z, hz⟩ := T.mem_range b
  exact ⟨z, hz⟩

def idealInProof_16 (M m : ℕ) : Set (SubalgebraOpensCarrier g) :=
  Set.range fun β : Fin m → CharZeroDerivationRankGermData g M => ∏ j, algebraMapSubalgebraOpens M (β j)

abbrev submoduleInProof_200 (M m : ℕ) : Submodule (fractionRingSubalgebraOpens_2 g) (SubalgebraOpensCarrier g) :=
  Submodule.span (fractionRingSubalgebraOpens_2 g) (idealInProof_16 (g := g) M m)

theorem submoduleSubmodule_14 {M n : ℕ} {r z : SubalgebraOpensCarrier g} (hr : r ∈ subfieldInProof_86 g)
    (hz : z ∈ submoduleInProof_200 (g := g) M n) : r * z ∈ submoduleInProof_200 (g := g) M n := by
  obtain ⟨w, rfl⟩ := hr
  exact Submodule.smul_mem _ w hz

theorem InjectiveInjectiveAlgebraMapMinor.submoduleSubmodule_16 {M c : ℕ} {B : Type} [CommRing B] [Algebra B (SubalgebraOpensCarrier g)]
    (T : InjectiveInjectiveAlgebraMapMinor g M c B) {m : ℕ} {x : SubalgebraOpensCarrier g} (hx : x ∈ iteratedPreimage B (algebraMapSubalgebraOpens (g := g) M) m) :
    x ∈ submoduleInProof_200 (g := g) M m := by
  have hmul : ∀ (a : CharZeroDerivationRankGermData g M) (n : ℕ) (z : SubalgebraOpensCarrier g), z ∈ submoduleInProof_200 (g := g) M n →
      algebraMapSubalgebraOpens M a * z ∈ submoduleInProof_200 (g := g) M (n + 1) := by
    intro a n z hz
    induction hz using Submodule.span_induction with
    | mem w hw =>
      obtain ⟨β, rfl⟩ := hw
      exact Submodule.subset_span ⟨Fin.cons a β, by simp [Fin.prod_univ_succ]⟩
    | zero => simp
    | add u v _ _ hu hvImpl => rw [mul_add]; exact add_mem hu hvImpl
    | smul r u _ hu => rw [mulIdentity_1220, mul_left_comm]; exact submoduleSubmodule_14 ⟨r, rfl⟩ hu
  unfold iteratedPreimage at hx
  induction hx using Submodule.pow_induction_on_left' with
  | algebraMap r =>
    have h1 := submoduleSubmodule_14 (T.algebraMapMembership_40 r)
      (Submodule.subset_span (⟨Fin.elim0, by simp⟩ : (1 : SubalgebraOpensCarrier g) ∈ idealInProof_16 (g := g) M 0))
    rwa [mul_one] at h1
  | add u v i _ _ hu hvImpl => exact add_mem hu hvImpl
  | mem_mul w hw i z _ hz =>
    induction hw using Submodule.span_induction with
    | mem w hw => obtain ⟨a, rfl⟩ := hw; exact hmul a i z hz
    | zero => simp
    | add u v _ _ hu hvImpl => rw [add_mul]; exact add_mem hu hvImpl
    | smul r u _ hu =>
      rw [smul_mul_assoc, Algebra.smul_def]
      exact submoduleSubmodule_14 (T.algebraMapMembership_40 r) hu

theorem cardBound_225 {M m : ℕ} (hM : 0 < M) (hm : 0 < m) {ι : Type} [Fintype ι]
    {v : ι → SubalgebraOpensCarrier g} (hvImpl : LinearIndependent (fractionRingSubalgebraOpens_2 g) v)
    (hmem : ∀ i, v i ∈ submoduleInProof_200 (g := g) M m) : Fintype.card ι ≤ (m * M ^ 2) ^ g := by
  classical
  obtain ⟨b, hbSImpl, hspanImpl, hb⟩ := exists_linearIndependent (fractionRingSubalgebraOpens_2 g) (idealInProof_16 (g := g) M m)
  have key : ∀ t : Finset (SubalgebraOpensCarrier g), (t : Set (SubalgebraOpensCarrier g)) ⊆ b → t.card ≤ (m * M ^ 2) ^ g := by
    intro t ht
    by_contra hlt
    choose β hβ using fun z : t => hbSImpl (ht z.2)
    obtain ⟨q, hq, hrel⟩ := subalgebraOpensDistinct hM hm (by rw [Fintype.card_coe]; omega) β
    have hRangeIdentity_7 : ∑ z : t, algebraMap (subalgebraOpens g) (fractionRingSubalgebraOpens_2 g) (q z) • (z : SubalgebraOpensCarrier g) = 0 := by
      have h := congrArg (algebraMap (subalgebraOpens_11 g) (SubalgebraOpensCarrier g)) hrel
      simp only [map_sum, map_mul, map_prod, map_zero, algebraMapIdentity_198] at h
      rw [← h]
      exact Finset.sum_congr rfl fun z _ => by rw [mulIdentity_1220, algebraMapIdentity_291, ← hβ z]; rfl
    have h0 := Fintype.linearIndependent_iff.1 (hb.comp (fun z : t => (⟨(z : SubalgebraOpensCarrier g), ht z.2⟩ : b))
      fun z z' h => Subtype.ext (congrArg Subtype.val h :)) _ hRangeIdentity_7
    exact hq (funext fun z => IsFractionRing.injective (subalgebraOpens g) (fractionRingSubalgebraOpens_2 g) ((h0 z).trans (map_zero _).symm))
  have hfin : b.Finite := by
    by_contra hinf
    obtain ⟨t, ht, hcard⟩ := Set.Infinite.exists_subset_card_eq hinf ((m * M ^ 2) ^ g + 1)
    have := key t ht
    omega
  have := hfin.fintype
  have h := linearIndependent_le_span' v hvImpl b (by rintro _ ⟨i, rfl⟩; rw [hspanImpl]; exact hmem i)
  rw [Cardinal.mk_fintype, Nat.cast_le] at h
  exact h.trans (by simpa [Set.toFinset_card] using key b.toFinset (by simp))

theorem subalgebraOpensAlgebraMap {M m : ℕ} {x : SubalgebraOpensCarrier g} (hx : x ∈ submoduleInProof_200 (g := g) M m) :
    ∃ q : subalgebraOpens g, q ≠ 0 ∧ ∃ F : subalgebraOpens_11 g, OpensInrCondition m F ∧
      algebraMap (subalgebraOpens_11 g) (SubalgebraOpensCarrier g) F = subalgebraOpens_7 g q * x := by
  induction hx using Submodule.span_induction with
  | mem w hw =>
    obtain ⟨β, rfl⟩ := hw
    refine ⟨1, one_ne_zero, ∏ j, subalgebraOpens_2 M (β j), ?_, by rw [map_one, one_mul, map_prod]; rfl⟩
    simpa using cardMembership_22 Finset.univ _ fun j => subalgebraOpens_34 M (β j)
  | zero => exact ⟨1, one_ne_zero, 0, subalgebraOpens_30 m, by simp⟩
  | add u v _ _ hu hvImpl =>
    obtain ⟨q, hq, F, hF, hFu⟩ := hu
    obtain ⟨q', hq', F', hF', hVolumeIdentity⟩ := hvImpl
    refine ⟨q * q', mul_ne_zero hq hq', subalgebraOpens_12 g q' * F + subalgebraOpens_12 g q * F', ?_, ?_⟩
    · simpa using ((subalgebraOpens_35 q').mul hF).add ((subalgebraOpens_35 q).mul hF')
    · rw [map_add, map_mul, map_mul, hFu, hVolumeIdentity, algebraMapIdentity_198, algebraMapIdentity_198, map_mul]
      ring
  | smul r u _ hu =>
    obtain ⟨q, hq, F, hF, hFu⟩ := hu
    obtain ⟨a, b, hb, hab⟩ := bNeMul_3 (g := g) ⟨r, rfl⟩
    refine ⟨b * q, mul_ne_zero hb hq, subalgebraOpens_12 g a * F, by simpa using (subalgebraOpens_35 a).mul hF, ?_⟩
    rw [map_mul, hFu, algebraMapIdentity_198, mulIdentity_1220, ← hab, map_mul]
    ring

section FieldOfModuli

variable {M c : ℕ} {B : Type} [CommRing B] [Algebra B (SubalgebraOpensCarrier g)]
  (P : DerivDerivationVolumeMinorData B (CharZeroDerivationRankGermData g M) g (algebraMapSubalgebraOpens (g := g) M))
  (hd : ∀ j f, P.deriv j f = derivationInProof_9 j f) (hcov : P.carrierInProof_2 = subalgebraOpens_13 M)
  (hvol : P.volume = subalgebraOpens_14 g c)

include hcov hvol in
theorem mulMemNatCastMemMem (E : Fin g → CharZeroDerivationRankGermData g M) (i j : Fin g) :
    P.polynomialMvPolynomial_7 E i j ∈ subfieldInProof_86 g := by
  rw [DerivDerivationVolumeMinorData.polynomialMvPolynomial_7, hvol, hcov]
  refine mul_mem (mul_mem (natCast_mem _ c) (subfieldMembership_5 _)) (detMemS_3 _ _ fun k l => ?_)
  rw [Matrix.updateRow_apply]
  split_ifs
  · rw [Pi.single_apply]
    split_ifs
    exacts [one_mem _, zero_mem _]
  · exact subfieldMembership_5 _

include hd in
theorem fieldEqSum (E : Fin g → CharZeroDerivationRankGermData g M) (i : Fin g) (x : SubalgebraOpensCarrier g) :
    P.field E i x = ∑ j, P.polynomialMvPolynomial_7 E i j * derivationInProof_9 j x := by
  simp [DerivDerivationVolumeMinorData.field, hd]

include hd hcov hvol in
theorem fieldMembership (E : Fin g → CharZeroDerivationRankGermData g M) (i : Fin g) {x : SubalgebraOpensCarrier g}
    (hx : x ∈ subringInProof_207 g) : P.field E i x ∈ subringInProof_207 g := by
  rw [fieldEqSum P hd]
  exact sum_mem fun j _ => mul_mem (subringEqR (mulMemNatCastMemMem P hcov hvol E i j)).1
    (subringMembership_67 j hx)

include hd in
theorem fieldIdentity_16 (E : Fin g → CharZeroDerivationRankGermData g M) (i : Fin g) {r : SubalgebraOpensCarrier g} (hr : r ∈ subfieldInProof_86 g)
    (x : SubalgebraOpensCarrier g) : P.field E i (r * x) = r * P.field E i x := by
  obtain ⟨z, rfl⟩ := hr
  have h0 : P.field E i (fractionRingSubalgebraOpens g z) = 0 := by simp [fieldEqSum P hd, valueEqZero_395]
  rw [Derivation.leibniz, h0, smul_zero, add_zero, smul_eq_mul]

include hd in
theorem algebraMapEqField (E : Fin g → CharZeroDerivationRankGermData g M) (j : Fin g) (x : SubalgebraOpensCarrier g) :
    algebraMap B (SubalgebraOpensCarrier g) (P.minor E) * derivationInProof_9 j x = ∑ i, P.carrierInProof_2 (E i) j * P.field E i x := by
  set A := Matrix.of fun i j => P.carrierInProof_2 (E i) j with hA
  have key : ∀ k, ∑ i, P.carrierInProof_2 (E i) j * P.polynomialMvPolynomial_7 E i k =
      P.volume * A.det * (1 : Matrix (Fin g) (Fin g) (SubalgebraOpensCarrier g)) k j := by
    intro k
    have h := congrFun (congrFun (Matrix.adjugate_mul A) k) j
    rw [Matrix.mul_apply, Matrix.smul_apply, smul_eq_mul] at h
    rw [mul_assoc, ← h, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [DerivDerivationVolumeMinorData.polynomialMvPolynomial_7, Matrix.adjugate_apply, hA, Matrix.of_apply]
    ring
  simp_rw [fieldEqSum P hd, Finset.mul_sum]
  rw [Finset.sum_comm]
  simp_rw [← mul_assoc, ← Finset.sum_mul, key, Matrix.one_apply, mul_ite, mul_one, mul_zero, ite_mul, zero_mul,
    Finset.sum_ite_eq', Finset.mem_univ, ite_true, P.hAlgebraMapEqVolume]
  rfl

def foldrField (E : Fin g → CharZeroDerivationRankGermData g M) (l : List (Fin g)) (x : SubalgebraOpensCarrier g) : SubalgebraOpensCarrier g :=
  l.foldr (fun i h => P.field E i h) x

theorem foldrFieldIdentity_2 (E : Fin g → CharZeroDerivationRankGermData g M) (l : List (Fin g)) (i : Fin g)
    (x : SubalgebraOpensCarrier g) : foldrField P E (l ++ [i]) x = foldrField P E l (P.field E i x) := by
  simp [foldrField, List.foldr_append]

theorem foldrFieldIdentity_3 (E : Fin g → CharZeroDerivationRankGermData g M) (l : List (Fin g)) {ι : Type} (s : Finset ι)
    (f : ι → SubalgebraOpensCarrier g) : foldrField P E l (∑ k ∈ s, f k) = ∑ k ∈ s, foldrField P E l (f k) := by
  induction l with
  | nil => rfl
  | cons i l ih => exact (congrArg (P.field E i) ih).trans (map_sum _ _ _)

include hd in
theorem foldrFieldIdentity (E : Fin g → CharZeroDerivationRankGermData g M) (l : List (Fin g)) {r : SubalgebraOpensCarrier g}
    (hr : r ∈ subfieldInProof_86 g) (x : SubalgebraOpensCarrier g) : foldrField P E l (r * x) = r * foldrField P E l x := by
  induction l with
  | nil => rfl
  | cons i l ih => exact (congrArg (P.field E i) ih).trans (fieldIdentity_16 P hd E i hr _)

include hd hcov hvol in
theorem foldrFieldMembership (E : Fin g → CharZeroDerivationRankGermData g M) (l : List (Fin g)) {x : SubalgebraOpensCarrier g}
    (hx : x ∈ subringInProof_207 g) : foldrField P E l x ∈ subringInProof_207 g := by
  induction l with
  | nil => exact hx
  | cons i l ih => exact fieldMembership P hd hcov hvol E i ih

include hd hcov hvol in
theorem foldrFieldEqZero {E : Fin g → CharZeroDerivationRankGermData g M} (hμ : algebraMap B (SubalgebraOpensCarrier g) (P.minor E) ≠ 0)
    (algebraMapInProof_178 : algebraMap B (SubalgebraOpensCarrier g) (P.minor E) ∈ subfieldInProof_86 g) {h : SubalgebraOpensCarrier g} (hh : h ∈ subringInProof_207 g)
    (hV : ∀ l, subalgebraOpens_32 (foldrField P E l h) = 0) (l : List (Fin g)) :
    foldrInProof_6 l h ∈ subringInProof_207 g ∧ ∀ l', subalgebraOpens_32 (foldrField P E l' (foldrInProof_6 l h)) = 0 := by
  induction l with
  | nil => exact ⟨hh, hV⟩
  | cons j l ih =>
    obtain ⟨hz, hW⟩ := ih
    refine ⟨subringMembership_67 j hz, fun l' => ?_⟩
    set μ := algebraMap B (SubalgebraOpensCarrier g) (P.minor E)
    have hcoefImpl : ∀ i, μ⁻¹ * P.carrierInProof_2 (E i) j ∈ subfieldInProof_86 g := fun i =>
      mul_mem (inv_mem algebraMapInProof_178) (by rw [hcov]; exact subfieldMembership_5 _)
    have hmem : ∀ i, foldrField P E l' (P.field E i (foldrInProof_6 l h)) ∈ subringInProof_207 g := fun i =>
      foldrFieldMembership P hd hcov hvol E l' (fieldMembership P hd hcov hvol E i hz)
    have hexpImpl : derivationInProof_9 j (foldrInProof_6 l h) = ∑ i, (μ⁻¹ * P.carrierInProof_2 (E i) j) * P.field E i (foldrInProof_6 l h) := by
      rw [← inv_mul_cancel_left₀ hμ (derivationInProof_9 j _), algebraMapEqField P hd, Finset.mul_sum]
      simp_rw [mul_assoc]
    show subalgebraOpens_32 (foldrField P E l' (derivationInProof_9 j (foldrInProof_6 l h))) = 0
    rw [hexpImpl, foldrFieldIdentity_3, Finset.sum_congr rfl fun i _ => foldrFieldIdentity P hd E l' (hcoefImpl i) _,
      sumIdentity_379 _ _ fun i _ => mul_mem (subringEqR (hcoefImpl i)).1 (hmem i)]
    refine Finset.sum_eq_zero fun i _ => ?_
    rw [mulIdentity_648 (subringEqR (hcoefImpl i)).1 (hmem i), ← foldrFieldIdentity_2, hW,
      mul_zero]

theorem foldrFieldIteratedPreimage (E : Fin g → CharZeroDerivationRankGermData g M) (c₀ : CharZeroDerivationRankGermData g M) {m : ℕ}
    {s : SubalgebraOpensCarrier g} (hs : s ∈ iteratedPreimage B (algebraMapSubalgebraOpens (g := g) M) m) (l : List (Fin g)) :
    algebraMapSubalgebraOpens M c₀ ^ (m + 2 * l.length) * foldrField P E l (s / algebraMapSubalgebraOpens M c₀ ^ m) ∈
      iteratedPreimage B (algebraMapSubalgebraOpens (g := g) M) (m + 2 * l.length) := by
  have hy := valueNeZero_47 (g := g) M
  induction l with
  | nil =>
    show algebraMapSubalgebraOpens M c₀ ^ (m + 2 * 0) * (s / algebraMapSubalgebraOpens M c₀ ^ m) ∈ _
    rwa [mul_zero, add_zero, mul_div_cancel₀ s (pow_ne_zero _ (hy c₀))]
  | cons i l ih =>
    have h1 := P.fieldMemIteratedPreimage hy E i c₀ ih
    rw [mul_div_cancel_left₀ _ (pow_ne_zero _ (hy c₀))] at h1
    rwa [List.length_cons, show m + 2 * (l.length + 1) = m + 2 * l.length + 2 by ring]

include hd hcov hvol in
theorem foldrFieldSubalgebraOpens {E : Fin g → CharZeroDerivationRankGermData g M}
    (hμ : algebraMap B (SubalgebraOpensCarrier g) (P.minor E) ≠ 0) (algebraMapInProof_178 : algebraMap B (SubalgebraOpensCarrier g) (P.minor E) ∈ subfieldInProof_86 g)
    {c₀ : CharZeroDerivationRankGermData g M} (hc₀ : expInProof_5 M c₀ ≠ 0) {m : ℕ} {s : SubalgebraOpensCarrier g} (hs : s ∈ submoduleInProof_200 (g := g) M m)
    (h : ∀ l, subalgebraOpens_32 (algebraMapSubalgebraOpens M c₀ ^ (m + 2 * l.length) *
      foldrField P E l (s / algebraMapSubalgebraOpens M c₀ ^ m)) = 0) : s = 0 := by
  obtain ⟨q, hq, F, hF, hFs⟩ := subalgebraOpensAlgebraMap hs
  set y₀ := algebraMapSubalgebraOpens (g := g) M c₀ with hy₀
  have hSubringIdentity_66 : y₀ ∈ subringInProof_207 g := algebraMapMemSubring_4 _
  have hSubalgebraOpensIdentity_2 : y₀⁻¹ ∈ subringInProof_207 g := ⟨1, subalgebraOpens_2 M c₀, by rwa [subalgebraOpensEqExp_3],
    by rw [map_one]; exact inv_mul_cancel₀ (valueNeZero_47 M c₀)⟩
  have hfz : s / y₀ ^ m ∈ subringInProof_207 g := by
    rw [div_eq_mul_inv, ← inv_pow]
    exact mul_mem ⟨F, subalgebraOpens_12 g q, by rwa [subalgebraOpensEqF], by rw [algebraMapIdentity_198, hFs, mul_comm]⟩
      (pow_mem hSubalgebraOpensIdentity_2 m)
  have hV : ∀ l, subalgebraOpens_32 (foldrField P E l (s / y₀ ^ m)) = 0 := fun l => by
    have h1 := h l
    rw [mulIdentity_648 (pow_mem hSubringIdentity_66 _) (foldrFieldMembership P hd hcov hvol E l hfz), hy₀, algebraMapSubalgebraOpens,
      ← map_pow, algebraMapIdentity_249, map_pow, subalgebraOpensEqExp_3] at h1
    exact (mul_eq_zero.1 h1).resolve_left (valueNeZero_328 (pow_ne_zero _ hc₀))
  have e : algebraMap (subalgebraOpens_11 g) (SubalgebraOpensCarrier g) F = (subalgebraOpens_7 g q * y₀ ^ m) * (s / y₀ ^ m) := by
    rw [hFs, mul_assoc, mul_div_cancel₀ s (pow_ne_zero _ (valueNeZero_47 M c₀))]
  have hqz : subalgebraOpens_7 g q ∈ subringInProof_207 g := algebraMapMemSubring_4 (subalgebraOpens_12 g q)
  have hF0 : F = 0 := fEqZero_10 hF fun l => by
    have h2 := foldrEqZero_3 (mul_mem hqz (pow_mem hSubringIdentity_66 m)) hfz
      (fun l => (foldrFieldEqZero P hd hcov hvol hμ algebraMapInProof_178 hfz hV l).2 []) l
    rw [← e, foldrEqAlgebraMap, algebraMapIdentity_249] at h2
    exact injectiveSubalgebraOpens (h2.trans (map_zero _).symm)
  rw [hF0, map_zero] at hFs
  exact (mul_eq_zero.1 hFs.symm).resolve_left (valueNeZero_328 hq)

end FieldOfModuli

section Bound

variable {M c : ℕ} {B : Type} [CommRing B] [Algebra B (SubalgebraOpensCarrier g)]

def InjectiveInjectiveAlgebraMapMinor.subalgebraInProof_240 (T : InjectiveInjectiveAlgebraMapMinor g M c B) : Subalgebra B (SubalgebraOpensCarrier g) where
  carrier := {x | x ∈ subringInProof_207 g ∧ subalgebraOpens_32 x ∈ Set.range (algebraMap B (SubalgebraOpensCarrier g))}
  mul_mem' := by
    rintro x x' ⟨hx, b, hb⟩ ⟨hx', b', hb'⟩
    exact ⟨mul_mem hx hx', b * b', by rw [mulIdentity_648 hx hx', map_mul, hb, hb']⟩
  add_mem' := by
    rintro x x' ⟨hx, b, hb⟩ ⟨hx', b', hb'⟩
    exact ⟨add_mem hx hx', b + b', by rw [addIdentity_403 hx hx', map_add, hb, hb']⟩
  algebraMap_mem' b := by
    obtain ⟨h1, h2⟩ := subringEqR (T.algebraMapMembership_40 b)
    exact ⟨h1, b, h2.symm⟩

theorem InjectiveInjectiveAlgebraMapMinor.iteratedPreimage_12 (T : InjectiveInjectiveAlgebraMapMinor g M c B) (n : ℕ) :
    iteratedPreimage B (algebraMapSubalgebraOpens (g := g) M) n ≤ Subalgebra.toSubmodule T.subalgebraInProof_240 := by
  have hy : ∀ a, algebraMapSubalgebraOpens (g := g) M a ∈ T.subalgebraInProof_240 := fun a =>
    ⟨algebraMapMemSubring_4 _, T.null a, by
      rw [algebraMapSubalgebraOpens, algebraMapIdentity_249, subalgebraOpensEqExp_3, T.hAlgebraMapEqSubalgebraOpens]⟩
  induction n with
  | zero => rw [iteratedPreimage, pow_zero, Submodule.one_le]; exact T.subalgebraInProof_240.one_mem
  | succ n ih =>
    rw [iteratedPreimage, pow_succ', Submodule.mul_le]
    exact fun u hu v hvImpl => T.subalgebraInProof_240.mul_mem
      ((Submodule.span_le (p := Subalgebra.toSubmodule T.subalgebraInProof_240)).2 (Set.range_subset_iff.2 hy) hu) (ih hvImpl)

theorem InjectiveInjectiveAlgebraMapMinor.linearIndependentIsDomain (hM : 0 < M) (h2 : 2 ∣ M) (T : InjectiveInjectiveAlgebraMapMinor g M c B) {m : ℕ}
    {ι : Type} [Fintype ι] {v : ι → SubalgebraOpensCarrier g} (hvImpl : LinearIndependent B v)
    (hmem : ∀ i, v i ∈ iteratedPreimage B (algebraMapSubalgebraOpens (g := g) M) m) : LinearIndependent (fractionRingSubalgebraOpens_2 g) v := by
  classical
  have : IsDomain B := T.injective.isDomain
  obtain ⟨P, hd, hcov, hvol, hminImpl⟩ := T.derivEqVolume hM h2
  obtain ⟨c₀, hc₀⟩ : ∃ c₀, T.null c₀ ≠ 0 := by
    by_contra hn
    push Not at hn
    have h1 := T.hIdealEqTop_2 (fun _ => ⟨0, hM⟩, fun _ => ⟨0, hM⟩)
    exact bot_ne_top ((Ideal.span_eq_bot.2 (by rintro _ ⟨a, -, rfl⟩; exact hn a)).symm.trans h1)
  obtain ⟨E, hE⟩ : ∃ E, T.minor E ≠ 0 := by
    by_contra hn
    push Not at hn
    exact bot_ne_top ((Ideal.span_eq_bot.2 (by rintro _ ⟨E, rfl⟩; exact hn E)).symm.trans T.hIdealEqTop)
  have hθ : expInProof_5 M c₀ ≠ 0 := fun h0 => hc₀ (T.injective (by rw [T.hAlgebraMapEqSubalgebraOpens, h0, map_zero, map_zero]))
  have hμ : algebraMap B (SubalgebraOpensCarrier g) (P.minor E) ≠ 0 := by
    rw [hminImpl]
    exact fun h0 => hE (T.injective (h0.trans (map_zero _).symm))
  set y₀ := algebraMapSubalgebraOpens (g := g) M c₀
  have hvalImpl : ∀ l i, y₀ ^ (m + 2 * l.length) * foldrField P E l (v i / y₀ ^ m) ∈ T.subalgebraInProof_240 :=
    fun l i => T.iteratedPreimage_12 _ (foldrFieldIteratedPreimage P E c₀ (hmem i) l)
  have hlinImpl : ∀ z : ι → SubalgebraOpensCarrier g, (∀ i, z i ∈ subfieldInProof_86 g) → ∀ l,
      subalgebraOpens_32 (y₀ ^ (m + 2 * l.length) * foldrField P E l ((∑ i, z i * v i) / y₀ ^ m)) =
        ∑ i, z i * subalgebraOpens_32 (y₀ ^ (m + 2 * l.length) * foldrField P E l (v i / y₀ ^ m)) := by
    intro z hz l
    have hz' := fun i => subringEqR (hz i)
    rw [Finset.sum_div, foldrFieldIdentity_3, Finset.mul_sum, Finset.sum_congr rfl fun i _ => by
      rw [mul_div_assoc, foldrFieldIdentity P hd E l (hz i), mul_left_comm],
      sumIdentity_379 _ _ fun i _ => mul_mem (hz' i).1 (hvalImpl l i).1]
    exact Finset.sum_congr rfl fun i _ => by rw [mulIdentity_648 (hz' i).1 (hvalImpl l i).1, (hz' i).2]
  choose w hw using fun (l : List (Fin g)) (i : ι) => (hvalImpl l i).2
  rw [Fintype.linearIndependent_iff]
  intro a ha i₀
  by_contra hi₀
  obtain ⟨b, ⟨i₁, -, hb⟩, hSize_6⟩ := sumEqZero_25 T.injective Finset.univ (fun i l => w l i)
    (fun i => fractionRingSubalgebraOpens g (a i)) ⟨i₀, Finset.mem_univ _, (map_ne_zero _).2 hi₀⟩ fun l => by
      simp_rw [hw]
      rw [← hlinImpl _ (fun i => ⟨a i, rfl⟩) l, show ∑ i, fractionRingSubalgebraOpens g (a i) * v i = 0 from ha, zero_div,
        show foldrField P E l 0 = 0 by simpa using foldrFieldIdentity_3 P E l (∅ : Finset (Fin 1)) fun _ => 0, mul_zero]
      simpa using algebraMapIdentity_249 (g := g) 0
  refine hb (Fintype.linearIndependent_iff.1 hvImpl b ?_ i₁)
  simp only [Algebra.smul_def]
  refine foldrFieldSubalgebraOpens P hd hcov hvol hμ (T.algebraMapMembership_40 _) hθ
    (sum_mem fun i _ => submoduleSubmodule_14 (T.algebraMapMembership_40 _) (T.submoduleSubmodule_16 (hmem i)))
    fun l => ?_
  rw [hlinImpl _ (fun i => T.algebraMapMembership_40 _) l]
  simp_rw [← hw, ← map_mul, ← map_sum]
  rw [hSize_6 l, map_zero]

end Bound

theorem InjectiveInjectiveAlgebraMapMinor.rankIteratedPreimage {M c : ℕ} {B : Type} [CommRing B] [Algebra B (SubalgebraOpensCarrier g)] (hM : 0 < M) (h2 : 2 ∣ M)
    (T : InjectiveInjectiveAlgebraMapMinor g M c B) {m : ℕ} (hm : 0 < m) :
    Module.rank B (iteratedPreimage B (algebraMapSubalgebraOpens (g := g) M) m) ≤ ((m * M ^ 2) ^ g : ℕ) := by
  have : Nontrivial B := ⟨⟨0, 1, fun h => zero_ne_one
    ((map_zero (algebraMap B (SubalgebraOpensCarrier g))).symm.trans ((congrArg _ h).trans (map_one _)))⟩⟩
  refine rank_le fun s hs => ?_
  have h := cardBound_225 hM hm (T.linearIndependentIsDomain hM h2
    (hs.map' (iteratedPreimage B (algebraMapSubalgebraOpens (g := g) M) m).subtype (Submodule.ker_subtype _)) fun i => i.1.2)
    fun i => T.submoduleSubmodule_16 i.1.2
  rwa [Fintype.card_coe] at h

end Arithmetic.AbelianHeights
