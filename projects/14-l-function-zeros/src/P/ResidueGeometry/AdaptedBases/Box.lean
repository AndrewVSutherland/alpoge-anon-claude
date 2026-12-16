module
public import P.Framework.PrimePowerFiltrations.StableGLAndDigitModels.Cone

@[expose] public section
open scoped BigOperators
set_option linter.unusedSectionVars false
noncomputable section
namespace ArithmeticProofFramework.PrimePowerModules.AddOrderOfCoeIsComplIffTheory
open ResidueGeometry
variable {p m : ℕ} [Fact p.Prime]

private theorem mvPolynomialIsHomogeneous : p.Prime := Fact.out

theorem zModEqZero {e : ℕ} (h : m + 1 ≤ e) : (p : ZMod (p ^ (m + 1))) ^ e = 0 := by
  rw [← Nat.cast_pow, ZMod.natCast_eq_zero_iff]
  exact pow_dvd_pow p h

theorem zModIff_3 {c : ZMod (p ^ (m + 1))} :
    (p : ZMod (p ^ (m + 1))) ^ (m + 1) ∣ c ↔ c = 0 := by
  refine ⟨fun ⟨k, hk⟩ => ?_, fun hc => hc ▸ dvd_zero _⟩
  rw [hk, zModEqZero le_rfl, zero_mul]

theorem zModIffPow {a : ℕ} (h : a ≤ m + 1) (v : ℕ) :
    (p : ZMod (p ^ (m + 1))) ^ a ∣ (v : ZMod (p ^ (m + 1))) ↔ p ^ a ∣ v := by
  refine ⟨fun ⟨k, hk⟩ => ?_,
    fun hvImpl => by simpa using Nat.cast_dvd_cast (α := ZMod (p ^ (m + 1))) hvImpl⟩
  have e : ((v : ℕ) : ZMod (p ^ (m + 1))) = ((p ^ a * k.val : ℕ) : ZMod (p ^ (m + 1))) := by
    rw [hk, Nat.cast_mul, Nat.cast_pow, ZMod.natCast_zmod_val]
  rw [ZMod.natCast_eq_natCast_iff] at e
  exact Nat.modEq_zero_iff_dvd.1
    ((e.of_dvd (pow_dvd_pow p h)).trans (Nat.modEq_zero_iff_dvd.2 (dvd_mul_right _ _)))

theorem zModIff_2 {a : ℕ} (h : a ≤ m + 1) (b : ℕ) (c : ZMod (p ^ (m + 1))) :
    (p : ZMod (p ^ (m + 1))) ^ a ∣ (p : ZMod (p ^ (m + 1))) ^ b * c ↔
      (p : ZMod (p ^ (m + 1))) ^ (a - b) ∣ c := by
  rcases le_or_gt a b with hab | hab
  · rw [Nat.sub_eq_zero_of_le hab, pow_zero]
    exact ⟨fun _ => one_dvd _, fun _ => (pow_dvd_pow _ hab).mul_right c⟩
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_lt hab
  rw [← ZMod.natCast_zmod_val c, ← Nat.cast_pow p b, ← Nat.cast_mul, zModIffPow h,
    zModIffPow (by omega), show b + k + 1 - b = k + 1 by omega,
    add_assoc, pow_add, Nat.mul_dvd_mul_iff_left (pow_pos mvPolynomialIsHomogeneous.pos b)]

theorem zModNeZero_12 {e : ℕ} (h : e ≤ m) : (p : ZMod (p ^ (m + 1))) ^ e ≠ 0 := by
  rw [← Nat.cast_pow, Ne, ZMod.natCast_eq_zero_iff, Nat.pow_dvd_pow_iff_le_right mvPolynomialIsHomogeneous.one_lt]
  omega

theorem one_ne_zero' : (1 : ZMod (p ^ (m + 1))) ≠ 0 := by
  simpa using zModNeZero_12 (p := p) (Nat.zero_le m)

theorem zModIff_5 {c : ZMod (p ^ (m + 1))} :
    digitAt p 0 c = 0 ↔ (p : ZMod (p ^ (m + 1))) ∣ c := by
  rw [digitAt, pow_zero, Nat.div_one, ZMod.natCast_eq_zero_iff]
  conv_rhs => rw [← ZMod.natCast_zmod_val c]
  simpa using (zModIffPow (p := p) (m := m) (a := 1) (by omega) c.val).symm

theorem addOrderOfEqPow {i : ℕ} (hi : i ≤ m + 1) :
    addOrderOf ((p : ZMod (p ^ (m + 1))) ^ (m + 1 - i)) = p ^ i := by
  rw [← Nat.cast_pow, ZMod.addOrderOf_coe _ (pow_ne_zero _ mvPolynomialIsHomogeneous.ne_zero),
    Nat.gcd_eq_right (pow_dvd_pow p (Nat.sub_le _ _)), Nat.pow_div (Nat.sub_le _ _) mvPolynomialIsHomogeneous.pos,
    Nat.sub_sub_self hi]

def box (g : stableGLModPow p m) (e : ℕ → ℕ) : subringInProof_5 p m where
  carrier := {a | ∀ l, (p : ZMod (p ^ (m + 1))) ^ e l ∣ g.1.symm a l}
  add_mem' ha hb l := by
    rw [map_add, Finsupp.add_apply]
    exact dvd_add (ha l) (hb l)
  zero_mem' l := by simp
  smul_mem' c a ha l := by
    rw [map_smul, Finsupp.smul_apply, smul_eq_mul]
    exact (ha l).mul_left c

variable {g : stableGLModPow p m} {e e' : ℕ → ℕ} {N : subringInProof_5 p m}

theorem piFinsetGtIcc {a : VectorModPow p m} :
    a ∈ box g e ↔ ∀ l, (p : ZMod (p ^ (m + 1))) ^ e l ∣ g.1.symm a l :=
  Iff.rfl

theorem finrankIdentityMemBox {c : ZMod (p ^ (m + 1))} {l : ℕ} (h : (p : ZMod (p ^ (m + 1))) ^ e l ∣ c) :
    c • ResidueGeometry.column g l ∈ box g e := fun k => by
  rw [map_smul, LinearEquiv.symm_apply_apply, Finsupp.smul_apply, smul_eq_mul]
  by_cases hk : k = l
  · subst hk
    simpa using h
  · simp [Ne.symm hk]

theorem aEqSupport (g : stableGLModPow p m) (a : VectorModPow p m) :
    a = ∑ l ∈ (g.1.symm a).support, g.1.symm a l • ResidueGeometry.column g l := by
  conv_lhs => rw [← g.1.apply_symm_apply a, ← (g.1.symm a).sum_single]
  rw [Finsupp.sum, map_sum]
  exact Finset.sum_congr rfl fun l _ => by rw [← Finsupp.smul_single_one, map_smul]

theorem boxLePow (h : ∀ l, e l ≤ m → (p : ZMod (p ^ (m + 1))) ^ e l • ResidueGeometry.column g l ∈ N) :
    box g e ≤ N := fun a ha => by
  rw [aEqSupport g a]
  refine N.sum_mem fun l _ => ?_
  obtain ⟨k, hk⟩ := piFinsetGtIcc.1 ha l
  rw [hk]
  by_cases hl : e l ≤ m
  · rw [mul_comm, mul_smul]
    exact N.smul_mem k (h l hl)
  · rw [zModEqZero (by omega), zero_mul, zero_smul]
    exact N.zero_mem

theorem boxBound (h : ∀ l, e' l ≤ e l) : box g e ≤ box g e' := fun _ ha =>
  piFinsetGtIcc.2 fun l => (pow_dvd_pow _ (h l)).trans (piFinsetGtIcc.1 ha l)

theorem boxIdentity_3 : box g e ⊔ box g e' = box g fun l => min (e l) (e' l) := by
  refine le_antisymm
    (sup_le (boxBound fun l => min_le_left _ _) (boxBound fun l => min_le_right _ _))
    (boxLePow fun l _ => ?_)
  rcases le_total (e l) (e' l) with hl | hl
  · rw [min_eq_left hl]
    exact Submodule.mem_sup_left (finrankIdentityMemBox dvd_rfl)
  · rw [min_eq_right hl]
    exact Submodule.mem_sup_right (finrankIdentityMemBox dvd_rfl)

theorem boxIdentity_4 : box g e ⊓ box g e' = box g fun l => max (e l) (e' l) := by
  refine le_antisymm (fun a ha l => ?_)
    (le_inf (boxBound fun l => le_max_left _ _) (boxBound fun l => le_max_right _ _))
  dsimp only
  rcases le_total (e l) (e' l) with hl | hl
  · rw [max_eq_right hl]
    exact piFinsetGtIcc.1 (Submodule.mem_inf.1 ha).2 l
  · rw [max_eq_left hl]
    exact piFinsetGtIcc.1 (Submodule.mem_inf.1 ha).1 l

theorem boxEqTop (g : stableGLModPow p m) : box g (fun _ => 0) = ⊤ :=
  eq_top_iff.2 fun _ _ => piFinsetGtIcc.2 fun _ => by simp

theorem boxEqBot (g : stableGLModPow p m) : box g (fun _ => m + 1) = ⊥ := by
  refine eq_bot_iff.2 fun a ha => (Submodule.mem_bot _).2 ?_
  have h0 : g.1.symm a = 0 := Finsupp.ext fun l => zModIff_3.1 (piFinsetGtIcc.1 ha l)
  simpa using congrArg g.1 h0

open Classical in
theorem spanEqBox (g : stableGLModPow p m) (S : Set ℕ) :
    (.span _ (ResidueGeometry.column g '' S) : subringInProof_5 p m) = box g fun l => if l ∈ S then 0 else m + 1 := by
  refine le_antisymm (Submodule.span_le.2 (Set.image_subset_iff.2 fun l hl => ?_))
    (boxLePow fun l hl => ?_)
  · have := finrankIdentityMemBox (g := g) (e := fun l => if l ∈ S then 0 else m + 1) (c := 1) (l := l)
      (by simp [hl])
    rwa [one_smul] at this
  · by_cases hS : l ∈ S
    · simp only [hS, ite_true, pow_zero, one_smul]
      exact Submodule.subset_span (Set.mem_image_of_mem _ hS)
    · simp [hS] at hl

theorem isComplSpan_3 (g : stableGLModPow p m) (S : Set ℕ) :
    IsCompl (.span _ (ResidueGeometry.column g '' S) : subringInProof_5 p m) (.span _ (ResidueGeometry.column g '' Sᶜ)) := by
  rw [spanEqBox, spanEqBox, isCompl_iff, disjoint_iff, codisjoint_iff, boxIdentity_4, boxIdentity_3,
    ← boxEqBot g, ← boxEqTop g]
  constructor <;> congr 1 <;> funext l <;> by_cases h : l ∈ S <;> simp [h]

theorem signIdentityEqBox (g : stableGLModPow p m) (d : ℕ) : signIdentity g d = box g fun l => if l < d then m + 1 else 0 := by
  rw [signIdentity, spanEqBox]
  congr 1
  funext l
  simp only [Set.mem_Ici]
  split_ifs <;> omega

theorem wittVectorEqBox (g : stableGLModPow p m) {d : ℕ} (j : Fin d → ℕ) :
    wittVector_3 g j = box g fun l => if h : l < d then m + 1 - j ⟨l, h⟩ else m + 1 := by
  rw [wittVector_3]
  refine le_antisymm (iSup_le fun l => (Submodule.span_singleton_le_iff_mem _ _).2
    (finrankIdentityMemBox (by simp [l.2]))) (boxLePow fun l hl => ?_)
  by_cases h : l < d
  · simp only [h, dite_true]
    exact Submodule.mem_iSup_of_mem ⟨l, h⟩ (Submodule.mem_span_singleton_self _)
  · simp [h] at hl

theorem wittVectorEqSpan_2 (g : stableGLModPow p m) (d : ℕ) :
    (wittVector_3 g fun _ : Fin d => m + 1) = .span _ (ResidueGeometry.column g '' Set.Iio d) := by
  rw [wittVectorEqBox, spanEqBox]
  congr 1
  funext l
  by_cases h : l < d <;> simp [h]

theorem zModIdentity_3 (s : ZMod (p ^ (m + 1))) :
    ∃ t : stableGLModPow p m, ResidueGeometry.column t 0 = basisVec 0 + s • basisVec 1 ∧ ∀ l, l ≠ 0 → ResidueGeometry.column t l = basisVec l := by
  let u : VectorModPow p m →ₗ[ZMod (p ^ (m + 1))] VectorModPow p m := (Finsupp.lapply 0).smulRight (s • basisVec 1)
  let f := LinearMap.id + u
  let f' := LinearMap.id - u
  have h1 : f ∘ₗ f' = LinearMap.id := LinearMap.ext fun x => by simp [f, f', u]
  have h2 : f' ∘ₗ f = LinearMap.id := LinearMap.ext fun x => by simp [f, f', u]
  let E : VectorModPow p m ≃ₗ[ZMod (p ^ (m + 1))] VectorModPow p m :=
    { f with invFun := f', left_inv := LinearMap.congr_fun h2, right_inv := LinearMap.congr_fun h1 }
  have hE : ∀ l, E (basisVec l) = basisVec l + if l = 0 then s • basisVec 1 else 0 := fun l => by
    by_cases h : l = 0 <;> simp [E, f, u, h]
  refine ⟨⟨E, Filter.eventually_atTop.2 ⟨1, fun n hn => ?_⟩⟩, by simpa using hE 0,
    fun l hl => by simpa [hl] using hE l⟩
  simpa [show n ≠ 0 by omega] using hE n

end ArithmeticProofFramework.PrimePowerModules.AddOrderOfCoeIsComplIffTheory
