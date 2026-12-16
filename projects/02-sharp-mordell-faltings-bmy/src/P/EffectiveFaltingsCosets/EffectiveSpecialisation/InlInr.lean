module
public import P.EffectiveVojtaInequality.VojtaBoundAssembly.Tangent
public import P.EffectiveFaltingsCosets.EffectiveSpecialisation.OptionElimBounded

@[expose] public section

noncomputable section
namespace Corollaries.GeneratedCotangent.AevalMvPowerSeriesTheory
open NumberField Height Module MvPolynomial Arithmetic.V.EffectiveForm

variable {ι F : Type} [Fintype ι] [DecidableEq ι] [Field F]

abbrev CorollariesGeneratedCotangentCarrier (ι : Type) (T : Finset ι) (r : ℕ) : Type :=
  {i : ι // i ∉ T} ⊕ (Fin (r + 1) × Fin (r + 1) × Bool)

def inlInr_110 (T : Finset ι) (r : ℕ) (i : ι) : T ⊕ CorollariesGeneratedCotangentCarrier ι T r :=
  if h : i ∈ T then .inl ⟨i, h⟩ else .inr (.inl ⟨i, h⟩)

def inrInProof_16 (T : Finset ι) {r : ℕ} (b l : Fin (r + 1)) (β : Bool) : T ⊕ CorollariesGeneratedCotangentCarrier ι T r :=
  .inr (.inr (b, l, β))

open Classical in
def mvPolynomialInProof_420 (T : Finset ι) (mvPolynomialInProof_19 : ι → MvPolynomial ι ℤ) {r : ℕ} (pointSubmodule : Fin (r + 1) → ι)
    (z : Fin (r + 1) → F) : CorollariesGeneratedCotangentCarrier ι T r → MvPolynomial (T ⊕ CorollariesGeneratedCotangentCarrier ι T r) ℤ
  | .inl i => rename (inlInr_110 T r) (mvPolynomialInProof_19 i)
  | .inr (b, l, false) => if z b = 0 then X (inrInProof_16 T b l false) else
      X (inlInr_110 T r (pointSubmodule b)) * X (inrInProof_16 T b l false) - X (inlInr_110 T r (pointSubmodule l))
  | .inr (b, l, true) => X (inrInProof_16 T b l true) - 1 - X (inrInProof_16 T b l false)

def inlInr_38 (T : Finset ι) {r : ℕ} (x : ι → F) (z : Fin (r + 1) → F) : T ⊕ CorollariesGeneratedCotangentCarrier ι T r → F
  | .inl t => x t
  | .inr (.inl i) => x i
  | .inr (.inr (b, l, false)) => z l / z b
  | .inr (.inr (b, l, true)) => 1 + z l / z b

def inlInr_49 (T : Finset ι) {r : ℕ} (v : T → ι → F) (pointSubmodule : Fin (r + 1) → ι)
    (z : Fin (r + 1) → F) (s : T) : T ⊕ CorollariesGeneratedCotangentCarrier ι T r → F
  | .inl t => if s = t then 1 else 0
  | .inr (.inl i) => v s i
  | .inr (.inr (b, l, _)) => (v s (pointSubmodule l) - z l / z b * v s (pointSubmodule b)) / z b

omit [Fintype ι] in
private theorem inlInrIdentity_11 (T : Finset ι) {r : ℕ} (x : ι → F) (z : Fin (r + 1) → F)
    (i : ι) : inlInr_38 T x z (inlInr_110 T r i) = x i := by
  unfold inlInr_110; split_ifs <;> rfl

omit [Fintype ι] in
private theorem inlInrEqX (T : Finset ι) {r : ℕ} (x : ι → F) (z : Fin (r + 1) → F) :
    inlInr_38 T x z ∘ inlInr_110 T r = x :=
  funext (inlInrIdentity_11 T x z)

omit [Fintype ι] in
private theorem injectiveInlInr_6 (T : Finset ι) (r : ℕ) : Function.Injective (inlInr_110 T r) := by
  intro i j h
  unfold inlInr_110 at h
  split_ifs at h <;> simp_all

omit [Fintype ι] in
private theorem inlInrNeInr (T : Finset ι) (r : ℕ) (i : ι)
    (k : Fin (r + 1) × Fin (r + 1) × Bool) : inlInr_110 T r i ≠ .inr (.inr k) := by
  unfold inlInr_110; split_ifs <;> simp

omit [Fintype ι] in
private theorem inlInrEqInl (T : Finset ι) (r : ℕ) (t : T) : inlInr_110 T r (t : ι) = .inl t := by
  simp [inlInr_110, t.2]

omit [Fintype ι] in
private theorem inlInrEqInr_2 (T : Finset ι) (r : ℕ) (i : {i : ι // i ∉ T}) :
    inlInr_110 T r (i : ι) = .inr (.inl i) := by
  simp [inlInr_110, i.2]

omit [Fintype ι] in
private theorem inlInrIdentity_13 (T : Finset ι) {r : ℕ} (v : T → ι → F) (pointSubmodule : Fin (r + 1) → ι)
    (z : Fin (r + 1) → F) (hv1 : ∀ s t : T, v s t = if s = t then 1 else 0) (s : T) (i : ι) :
    inlInr_49 T v pointSubmodule z s (inlInr_110 T r i) = v s i := by
  unfold inlInr_110
  split_ifs with h
  · exact (hv1 s ⟨i, h⟩).symm
  · rfl

private theorem mvPolynomialEqZero_36 {σ τ : Type} (f : σ → τ) (k : τ) (hk : ∀ i, f i ≠ k)
    (p : MvPolynomial σ ℤ) : pderiv k (rename f p) = 0 := by
  classical
  induction p using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp [hp, hq]
  | mul_X p a h => simp [Derivation.leibniz, h, hk a]

private theorem aevalIdentity_202 {σ : Type} [DecidableEq σ] (y : σ → F) (j k : σ) :
    aeval y (pderiv j (X k : MvPolynomial σ ℤ)) = if k = j then 1 else 0 := by
  rw [pderiv_X, Pi.single_apply]; split_ifs <;> simp

omit [Fintype ι] in
private theorem aevalIdentity_854 (T : Finset ι) {r : ℕ} (x : ι → F)
    (z : Fin (r + 1) → F) (P : MvPolynomial ι ℤ) (t : T) :
    aeval (inlInr_38 T x z) (pderiv (.inl t) (rename (inlInr_110 T r) P)) =
      aeval x (pderiv (t : ι) P) := by
  rw [← inlInrEqInl T r t, pderiv_rename (injectiveInlInr_6 T r), aeval_rename, inlInrEqX]

omit [Fintype ι] in
private theorem aevalIdentity_810 (T : Finset ι) {r : ℕ} (x : ι → F)
    (z : Fin (r + 1) → F) (P : MvPolynomial ι ℤ) (k : {i : ι // i ∉ T}) :
    aeval (inlInr_38 T x z) (pderiv (.inr (.inl k)) (rename (inlInr_110 T r) P)) =
      aeval x (pderiv (k : ι) P) := by
  rw [← inlInrEqInr_2 T r k, pderiv_rename (injectiveInlInr_6 T r), aeval_rename,
    inlInrEqX]

omit [Fintype ι] in
private theorem pderivEqZero_38 (T : Finset ι) {r : ℕ} (P : MvPolynomial ι ℤ)
    (k : Fin (r + 1) × Fin (r + 1) × Bool) :
    pderiv (.inr (.inr k)) (rename (inlInr_110 T r) P) = 0 :=
  mvPolynomialEqZero_36 _ _ (fun i => inlInrNeInr T r i k) P

theorem arithmeticEffectiveForm_18 (T : Finset ι) (mvPolynomialInProof_19 : ι → MvPolynomial ι ℤ) (x : ι → F)
    (hx : AevalPderivCondition T mvPolynomialInProof_19 x) {r : ℕ} (pointSubmodule : Fin (r + 1) → ι) (z : Fin (r + 1) → F)
    (hxc : ∀ l, x (pointSubmodule l) = z l) (v : T → ι → F)
    (hv1 : ∀ s t : T, v s t = if s = t then 1 else 0)
    (hvImpl : ∀ s, ∀ i ∉ T, ∑ j, v s j * aeval x (pderiv j (mvPolynomialInProof_19 i)) = 0) :
    Arithmetic.V.EffectiveForm.TangentImpl (mvPolynomialInProof_420 T mvPolynomialInProof_19 pointSubmodule z) (inlInr_38 T x z) (inlInr_49 T v pointSubmodule z) := by
  have hcomp := inlInrEqX T (r := r) x z
  refine ⟨?_, ?_, fun s t => rfl, ?_⟩
  · rintro (i | ⟨b, l, _ | _⟩)
    · simp [mvPolynomialInProof_420, aeval_rename, hcomp, hx.1 i i.2]
    · by_cases hb : z b = 0
      · simp [mvPolynomialInProof_420, hb, inrInProof_16, inlInr_38]
      · simp only [mvPolynomialInProof_420, hb, ↓reduceIte, map_sub, map_mul, aeval_X, inlInrIdentity_11, hxc,
          inrInProof_16]
        change z b * (z l / z b) - z l = 0
        rw [mul_div_cancel₀ _ hb, sub_self]
    · simp [mvPolynomialInProof_420, inrInProof_16, inlInr_38]
  · intro hdetImpl
    obtain ⟨u, hu, boundedDegree_139⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdetImpl
    apply hu
    have mulLeAdd : ∀ j,
        ∑ k, aeval (inlInr_38 T x z) (pderiv (.inr k) (mvPolynomialInProof_420 T mvPolynomialInProof_19 pointSubmodule z j)) * u k = 0 :=
      fun j => by simpa [Matrix.mulVec, dotProduct] using congrFun boundedDegree_139 j
    have elimPos : ∀ i, u (.inl i) = 0 := by
      have hw := hx.2 (fun l => if h : l ∈ T then 0 else u (.inl ⟨l, h⟩))
        (fun l hl => by simp [hl])
        (fun i hi => by
          have h := mulLeAdd (.inl ⟨i, hi⟩)
          rw [Fintype.sum_sum_type] at h
          simp only [mvPolynomialInProof_420, aevalIdentity_810, pderivEqZero_38, map_zero, zero_mul,
            Finset.sum_const_zero, add_zero] at h
          rw [← Fintype.sum_subtype_add_sum_subtype (· ∈ T),
            Finset.sum_eq_zero (fun k _ => by simp [k.2]), zero_add, ← h]
          exact Fintype.sum_equiv (Equiv.refl _) _ _ fun k => by simp [k.2, mul_comm])
      intro i
      simpa [i.2] using congrFun hw i
    have hquot : ∀ b l, u (.inr (b, l, false)) = 0 := by
      intro b l
      have h := mulLeAdd (.inr (b, l, false))
      rw [Fintype.sum_sum_type] at h
      by_cases hb : z b = 0
      · simpa [mvPolynomialInProof_420, hb, inrInProof_16, -pderiv_X, aevalIdentity_202, elimPos] using h
      · simpa [mvPolynomialInProof_420, hb, inrInProof_16, -pderiv_X, aevalIdentity_202, Derivation.leibniz, elimPos,
          inlInrNeInr, inlInrIdentity_11, hxc] using h
    have hshift : ∀ b l, u (.inr (b, l, true)) = 0 := by
      intro b l
      have h := mulLeAdd (.inr (b, l, true))
      rw [Fintype.sum_sum_type] at h
      simpa [mvPolynomialInProof_420, inrInProof_16, -pderiv_X, aevalIdentity_202, elimPos, hquot, Finset.sum_sub_distrib,
        sub_mul] using h
    funext j
    rcases j with i | ⟨b, l, _ | _⟩
    · exact elimPos i
    · exact hquot b l
    · exact hshift b l
  · intro s j
    rcases j with i | ⟨b, l, _ | _⟩
    · simp only [mvPolynomialInProof_420]
      rw [Fintype.sum_sum_type, Fintype.sum_sum_type]
      simp only [aevalIdentity_854, aevalIdentity_810, pderivEqZero_38, map_zero,
        mul_zero, Finset.sum_const_zero, add_zero]
      have h := hvImpl s i i.2
      rw [← Fintype.sum_subtype_add_sum_subtype (· ∈ T)] at h
      rw [← h]
      refine congrArg₂ (· + ·) ?_ ?_
      · refine Finset.sum_congr (congrArg (@Finset.univ _) (Subsingleton.elim _ _)) fun t _ => ?_
        rw [hv1]
        rfl
      · exact Fintype.sum_equiv (Equiv.refl _) _ _ fun k => rfl
    · by_cases hb : z b = 0
      · simp [mvPolynomialInProof_420, hb, inrInProof_16, -pderiv_X, aevalIdentity_202, inlInr_49]
      · simp only [mvPolynomialInProof_420, hb, ↓reduceIte, inrInProof_16, map_sub, Derivation.leibniz, smul_eq_mul,
          map_add, map_mul, aeval_X, inlInrIdentity_11, hxc, aevalIdentity_202, mul_ite, mul_one,
          mul_zero, mul_sub, mul_add, Finset.sum_sub_distrib, Finset.sum_add_distrib,
          Finset.sum_ite_eq, Finset.mem_univ, inlInrIdentity_13 T v pointSubmodule z hv1]
        change (v s (pointSubmodule l) - z l / z b * v s (pointSubmodule b)) / z b * z b + v s (pointSubmodule b) * (z l / z b) -
          v s (pointSubmodule l) = 0
        field_simp
        ring
    · simp [mvPolynomialInProof_420, inrInProof_16, -pderiv_X, aevalIdentity_202, inlInr_49, mul_sub,
        Finset.sum_sub_distrib]

omit [Fintype ι] in
theorem boundedDegreeMvPolynomial_39 (T : Finset ι) (mvPolynomialInProof_19 : ι → MvPolynomial ι ℤ) {m : ℕ}
    (hm : ∀ i ∉ T, Bounded m (mvPolynomialInProof_19 i)) {r : ℕ} (pointSubmodule : Fin (r + 1) → ι) (z : Fin (r + 1) → F)
    (j : CorollariesGeneratedCotangentCarrier ι T r) : Bounded (m + 3) (mvPolynomialInProof_420 T mvPolynomialInProof_19 pointSubmodule z j) := by
  rcases j with i | ⟨b, l, _ | _⟩
  · exact ((hm i i.2).rename _).mono (by omega)
  · by_cases hb : z b = 0
    · simp only [mvPolynomialInProof_420, hb, ↓reduceIte]
      exact (boundedDegreeMvPolynomial _).mono (by omega)
    · simp only [mvPolynomialInProof_420, hb, ↓reduceIte]
      exact (((boundedDegreeMvPolynomial _).mul (boundedDegreeMvPolynomial _)).intermediateFieldGt ((boundedDegreeMvPolynomial _).mono (by norm_num))).mono
        (by omega)
  · exact (((boundedDegreeMvPolynomial _).intermediateFieldGt (boundedDegreeMvPolynomial_2 1)).intermediateFieldGt ((boundedDegreeMvPolynomial _).mono (by norm_num))).mono
      (by omega)

theorem cardEqFinrank_5 (T : Finset ι) (r : ℕ) :
    Fintype.card (T ⊕ CorollariesGeneratedCotangentCarrier ι T r) = Fintype.card ι + 2 * (r + 1) ^ 2 := by
  have hT := Finset.card_le_univ T
  have hr : (r + 1) * ((r + 1) * 2) = 2 * (r + 1) ^ 2 := by ring
  simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin, Fintype.card_bool,
    Fintype.card_coe, Fintype.card_subtype_compl]
  omega

end Corollaries.GeneratedCotangent.AevalMvPowerSeriesTheory
