import P.DiophantineApplications.TwoAdicResidueFields.DirLen

noncomputable section
namespace Arithmetic.TwoAdicEighthPowers.AlgEtaleCoordinatesCondition
open Classical Arithmetic.FourTermSeventhPowers Arithmetic.PadicValuationGraphs Arithmetic.TwoAdicEighthPowers Arithmetic.TwoAdicEighthPowers.elimInProof_16 Arithmetic.TwoAdicEighthPowers.StdElimCondition

variable {K F : Type} [NormedField K] [Field F] [Algebra K F] {D : Derivation K F F}
local notation "ι" => algebraMap K F

theorem powLePowLeftSuccLeSuccLe {a b : Γ} (ha : a ≠ 0) (hb : b ≠ 0) (h : a ≤ b) : logLeNatAbs a ≤ logLeNatAbs b := by
  rcases (multiplicativeIff ha hb).1 h with h | ⟨h, -⟩
  · exact h.le
  · exact h.le
theorem bLtA {a b : Γ} (ha : a ≠ 0) (h : b = 0 ∨ logLeNatAbs b < logLeNatAbs a) : b < a := by
  rcases h with h | h
  · rw [h]; exact zero_lt_iff.2 ha
  · by_cases hb : b = 0
    · rw [hb]; exact zero_lt_iff.2 ha
    exact lt_of_le_of_ne ((multiplicativeIff hb ha).2 (Or.inl h)) fun e => by rw [e] at h; exact lt_irrefl _ h

theorem mvPolynomialEqAdjoin (S : DualNumberInProof 2 K F D) {g h : F} (hg : g ≠ 0) (hh : S.finsuppStrictBound h = 0 ∨ logLeNatAbs (S.finsuppStrictBound h) < logLeNatAbs (S.finsuppStrictBound g)) :
    S.finsuppStrictBound (g + h) = S.finsuppStrictBound g ∧ ∀ d, S.w d (g + h) = S.w d g := by
  have l := bLtA ((Valuation.ne_zero_iff _).2 hg) hh
  exact ⟨S.finsuppStrictBound.map_add_eq_of_lt_left l, fun d => (S.w d).map_add_eq_of_lt_left (ltOfNotGeNotGeLt (S := S) d l)⟩

variable {base : Set F} {algebraMapIff : (F → F) → Set F}

theorem lenIdentity_3 (C : Complex 2 K F D base algebraMapIff) {z z' : C.V} {d : (C.S z).Dir} {d' : (C.S z').Dir}
    (he : C.Edge ⟨z, d⟩ ⟨z', d'⟩) {g t : F} (k : ℕ) (hg0 : g ≠ 0) (ht0Impl : t ≠ 0)
    (hT : g ∈ algebraMapIff ((C.S z).δ d) ∧ t ∈ algebraMapIff ((C.S z).δ d)) (h0 : logLeNatAbs ((C.S z).finsuppStrictBound t) = 0) :
    ∃ len : ℝ, 0 < len ∧ existsMatrixTrace (C.S z') g t k =
      existsMatrixTrace (C.S z) g t k - len * (primrecSucc ((C.S z).w d g) - k * min 0 (primrecSucc ((C.S z).w d t)) : ℤ) := by
  obtain ⟨-, len, hlen, hl⟩ := C.edge _ _ he
  have eg := (hl g hT.1).2.1
  have etaleLam := (hl t hT.2).2.1
  rw [(C.S z').size, (C.S z).size] at eg etaleLam
  refine ⟨len, hlen, ?_⟩
  unfold existsMatrixTrace
  rw [eg, etaleLam, h0, max_self]
  rcases le_total 0 (primrecSucc ((C.S z).w d t)) with h | h
  · rw [min_eq_left h, max_eq_left (by nlinarith [show (0 : ℝ) ≤ primrecSucc ((C.S z).w d t) by exact_mod_cast h])]
    push_cast; ring
  · rw [min_eq_right h, max_eq_right (by nlinarith [show (primrecSucc ((C.S z).w d t) : ℝ) ≤ 0 by exact_mod_cast h])]
    push_cast; ring

theorem valueNonneg_416 (C : Complex 2 K F D base algebraMapIff) {z : C.V} (d : (C.S z).Dir) {g t : F} (k : ℕ) (hg0 : g ≠ 0)
    (ht0Impl : t ≠ 0) (htbImpl : t ∈ base) (hT : g ∈ algebraMapIff ((C.S z).δ d) ∧ t ∈ algebraMapIff ((C.S z).δ d) ∧ t⁻¹ ∈ algebraMapIff ((C.S z).δ d))
    (hflatImpl : logLeNatAbs ((C.S z).finsuppStrictBound t) = 0 → ∀ d, primrecSucc ((C.S z).w d t) = 0)
    (hE : ∀ z' d', C.Edge ⟨z, d⟩ ⟨z', d'⟩ → existsMatrixTrace (C.S z') g t k ≤ existsMatrixTrace (C.S z) g t k)
    (hF : ∀ R : Subalgebra K F, (∀ x ∈ base, x ∈ R ∧ x⁻¹ ∈ R) → (∀ x ∈ R, D x ∈ R ∧ (C.S z).δ d x ∈ R) → g ∈ R)
    (hU : ∀ u : Valuation F Γ, PlaceImpl K u → (∀ x, u ((C.S z).δ d x) ≤ u x) → u g ≤ max 1 (u t) ^ k) :
    0 ≤ lamToNNReal (C.S z) g t k d := by
  have matrixInProof_26 : ∀ d, (C.S z).w d t ≠ 0 := fun d => (Valuation.ne_zero_iff _).2 ht0Impl
  rcases C.kinds z d with ⟨⟨z', d'⟩, he⟩ | ⟨R, hR, hR'⟩ | ⟨n, -, u, hu1, hu2, -, hu3, hu⟩
  · obtain ⟨len, hlen, e⟩ := lenIdentity C he k hg0 ht0Impl hT hflatImpl
    have := hE z' d' he
    rw [e] at this
    have : (0 : ℝ) ≤ lamToNNReal (C.S z) g t k d := by
      by_contra h; push_neg at h; nlinarith
    exact_mod_cast this
  · have rationalPointAlgebraicNumbersMem := (hR' g (hF R hR fun x hx => ⟨(hR' x hx).1, (hR' x hx).2.1⟩)).2.2
    have addBoundMinpolyIdentity := (hR' t (hR t htbImpl).1).2.2
    have sumMemMulCommMem := (hR' t⁻¹ (hR t htbImpl).2).2.2
    rw [map_inv₀, primrecSuccIdentity_4 (matrixInProof_26 d)] at sumMemMulCommMem
    have : primrecSucc ((C.S z).w d t) = 0 := by omega
    unfold lamToNNReal; rw [this]; simp only [mul_zero, ite_self, sub_zero]; exact rationalPointAlgebraicNumbersMem
  · have hP : PlaceImpl K u := ⟨hu1, hu2⟩
    have inlInrSubmodule := hU u hP hu3
    obtain ⟨eg, -⟩ := hu g hT.1
    obtain ⟨etaleLam, ht1Impl⟩ := hu t hT.2.1
    obtain ⟨-, hi1⟩ := hu t⁻¹ hT.2.2
    have un : ∀ x : F, x ≠ 0 → u x ≠ 0 := fun x hx => (Valuation.ne_zero_iff _).2 hx
    unfold lamToNNReal; rw [eg]
    rcases lt_trichotomy (logLeNatAbs ((C.S z).finsuppStrictBound t)) 0 with h | h | h
    · rw [if_neg (not_lt.2 h.le)]
      have := ht1Impl (zLtOne (matrixInProof_26 d) (by rw [(C.S z).size]; exact h)).le
      rw [max_eq_left this, one_pow] at inlInrSubmodule
      simpa using primrecSuccNonneg_6 (un g hg0) (hu1 g) inlInrSubmodule
    · rw [if_neg (by rw [h]; exact lt_irrefl _)]
      have := ht1Impl (aLeOne (matrixInProof_26 d) (by rw [(C.S z).size, h]) (by rw [hflatImpl h d]))
      rw [max_eq_left this, one_pow] at inlInrSubmodule
      simpa using primrecSuccNonneg_6 (un g hg0) (hu1 g) inlInrSubmodule
    · rw [if_pos h, etaleLam]
      have h1 : (C.S z).w d t⁻¹ ≤ 1 := by
        rw [map_inv₀]; exact (inv_lt_one_of_one_lt₀ (oneLtA (matrixInProof_26 d) (by rw [(C.S z).size]; exact h))).le
      have := primrecSuccNonneg_6 (un _ (inv_ne_zero ht0Impl)) (hu1 _) (hi1 h1)
      rw [map_inv₀, primrecSuccIdentity_4 (un t ht0Impl)] at this
      have hDir_2 : 1 ≤ u t := oneLeA (un t ht0Impl) (hu1 t) (by omega)
      rw [max_eq_right hDir_2] at inlInrSubmodule
      rcases (multiplicativeIff (un g hg0) (pow_ne_zero _ (un t ht0Impl))).1 inlInrSubmodule with h' | ⟨-, h'⟩
      · rw [hu1, subEqCard_2 (un t ht0Impl), hu1, mul_zero] at h'; exact absurd h' (lt_irrefl _)
      · rw [primrecSuccIdentity_2 (un t ht0Impl)] at h'; omega

theorem minLePrimrecSucc_2 (C : Complex 2 K F D base algebraMapIff) {z : C.V} (d : (C.S z).Dir) {g t : F} (k : ℕ) (hg0 : g ≠ 0)
    (ht0Impl : t ≠ 0) (htbImpl : t ∈ base) (hT : g ∈ algebraMapIff ((C.S z).δ d) ∧ t ∈ algebraMapIff ((C.S z).δ d))
    (h0 : logLeNatAbs ((C.S z).finsuppStrictBound t) = 0)
    (hE : ∀ z' d', C.Edge ⟨z, d⟩ ⟨z', d'⟩ → existsMatrixTrace (C.S z') g t k ≤ existsMatrixTrace (C.S z) g t k)
    (hF : ∀ R : Subalgebra K F, (∀ x ∈ base, x ∈ R ∧ x⁻¹ ∈ R) → (∀ x ∈ R, D x ∈ R ∧ (C.S z).δ d x ∈ R) → g ∈ R)
    (hU : ∀ u : Valuation F Γ, PlaceImpl K u → (∀ x, u ((C.S z).δ d x) ≤ u x) → u g ≤ max 1 (u t) ^ k) :
    k * min 0 (primrecSucc ((C.S z).w d t)) ≤ primrecSucc ((C.S z).w d g) := by
  rcases C.kinds z d with ⟨⟨z', d'⟩, he⟩ | ⟨R, hR, hR'⟩ | ⟨n, -, u, hu1, hu2, -, hu3, hu⟩
  · obtain ⟨len, hlen, e⟩ := lenIdentity_3 C he k hg0 ht0Impl hT h0
    have := hE z' d' he
    rw [e] at this
    have : (0 : ℝ) ≤ ((primrecSucc ((C.S z).w d g) - k * min 0 (primrecSucc ((C.S z).w d t)) : ℤ) : ℝ) := by
      by_contra h; push_neg at h; nlinarith
    have h2 : 0 ≤ primrecSucc ((C.S z).w d g) - k * min 0 (primrecSucc ((C.S z).w d t)) := by exact_mod_cast this
    omega
  · have rationalPointAlgebraicNumbersMem := (hR' g (hF R hR fun x hx => ⟨(hR' x hx).1, (hR' x hx).2.1⟩)).2.2
    have addBoundMinpolyIdentity := (hR' t (hR t htbImpl).1).2.2
    have : min 0 (primrecSucc ((C.S z).w d t)) = 0 := min_eq_left addBoundMinpolyIdentity
    rw [this, mul_zero]; exact rationalPointAlgebraicNumbersMem
  · have hP : PlaceImpl K u := ⟨hu1, hu2⟩
    have inlInrSubmodule := hU u hP hu3
    obtain ⟨eg, -⟩ := hu g hT.1
    obtain ⟨etaleLam, -⟩ := hu t hT.2
    have un : ∀ x : F, x ≠ 0 → u x ≠ 0 := fun x hx => (Valuation.ne_zero_iff _).2 hx
    rw [eg, etaleLam]
    rcases le_total 0 (primrecSucc (u t)) with h | h
    · rw [min_eq_left h, mul_zero]
      rw [max_eq_left (aLeOne (un t ht0Impl) (by rw [hu1]) h), one_pow] at inlInrSubmodule
      exact primrecSuccNonneg_6 (un g hg0) (hu1 g) inlInrSubmodule
    · rw [min_eq_right h]
      rw [max_eq_right (oneLeA (un t ht0Impl) (hu1 t) h)] at inlInrSubmodule
      rcases (multiplicativeIff (un g hg0) (pow_ne_zero _ (un t ht0Impl))).1 inlInrSubmodule with h' | ⟨-, h'⟩
      · rw [hu1, subEqCard_2 (un t ht0Impl), hu1, mul_zero] at h'; exact absurd h' (lt_irrefl _)
      · rw [primrecSuccIdentity_2 (un t ht0Impl)] at h'; exact h'

theorem valueEqZero_910 (S : DualNumberInProof 2 K F D) {g t : F} (k : ℕ) (nonneg : ∀ d, 0 ≤ lamToNNReal S g t k d) : ∀ d, lamToNNReal S g t k d = 0 := by
  have fg := S.fin g
  have finiteTypeEqSpec := S.fin t
  have fin : (Function.support fun d => lamToNNReal S g t k d).Finite := by
    refine (fg.union finiteTypeEqSpec).subset fun d hd => ?_
    by_contra h
    simp only [Set.mem_union, Set.mem_setOf_eq, not_or, not_not] at h
    exact hd (by simp [lamToNNReal, h.1, h.2])
  have sum : ∑ᶠ d, lamToNNReal S g t k d = 0 := by
    unfold lamToNNReal
    by_cases h : 0 < logLeNatAbs (S.finsuppStrictBound t)
    · simp only [if_pos h]
      rw [finsum_sub_distrib fg (finiteTypeEqSpec.subset fun d hd => by
        simp only [Function.mem_support, ne_eq] at hd ⊢; exact fun e => hd (by rw [e, mul_zero])),
        ← mul_finsum (fun d => primrecSucc (S.w d t)) (k : ℤ), S.sum g, S.sum t]; simp
    · simp only [if_neg h, mul_zero, sub_zero]; exact S.sum g
  intro d
  refine le_antisymm ?_ (nonneg d)
  rw [← sum]; exact single_le_finsum d fin nonneg

section evalEqZero_3
variable (C : Complex 2 K F D base algebraMapIff) (submoduleInProof_94 : (F → F) → F) (t : F) (k : ℕ) (θ : ℝ)

def submoduleInProof_415 (z : C.V) : ℝ := if submoduleInProof_94 (C.S z).δ0 = 0 then θ else existsMatrixTrace (C.S z) (submoduleInProof_94 (C.S z).δ0) t k

structure FamImpl : Prop where
  tm : ∀ δ, submoduleInProof_94 δ ∈ algebraMapIff δ ∧ t ∈ algebraMapIff δ ∧ t⁻¹ ∈ algebraMapIff δ
  coeffIffRange : ∀ R : Subalgebra K F, (∀ x ∈ base, x ∈ R ∧ x⁻¹ ∈ R) → ∀ δ : F → F, (∀ x ∈ R, D x ∈ R ∧ δ x ∈ R) → submoduleInProof_94 δ ∈ R
  pl : ∀ (δ : F → F) (u : Valuation F Γ), PlaceImpl K u → (∀ x, u (δ x) ≤ u x) → u (submoduleInProof_94 δ) ≤ max 1 (u t) ^ k
  cl : ∀ z (d : (C.S z).Dir), (C.S z).finsuppStrictBound (submoduleInProof_94 ((C.S z).δ d) - submoduleInProof_94 (C.S z).δ0) = 0 ∨
    logLeNatAbs ((C.S z).finsuppStrictBound (submoduleInProof_94 ((C.S z).δ d) - submoduleInProof_94 (C.S z).δ0)) ≤ θ + k * max 0 (logLeNatAbs ((C.S z).finsuppStrictBound t))
end evalEqZero_3

variable {C : Complex 2 K F D base algebraMapIff} {submoduleInProof_94 : (F → F) → F} {t : F} {k : ℕ} {θ : ℝ}

theorem submoduleIdentity_270 (hF : FamImpl C submoduleInProof_94 t k θ) {z : C.V} (h0 : submoduleInProof_94 (C.S z).δ0 ≠ 0)
    (hM : θ < existsMatrixTrace (C.S z) (submoduleInProof_94 (C.S z).δ0) t k) (d : (C.S z).Dir) :
    (C.S z).finsuppStrictBound (submoduleInProof_94 ((C.S z).δ d)) = (C.S z).finsuppStrictBound (submoduleInProof_94 (C.S z).δ0) ∧
      ∀ d', (C.S z).w d' (submoduleInProof_94 ((C.S z).δ d)) = (C.S z).w d' (submoduleInProof_94 (C.S z).δ0) := by
  have := mvPolynomialEqAdjoin (C.S z) h0 (h := submoduleInProof_94 ((C.S z).δ d) - submoduleInProof_94 (C.S z).δ0) (by
    rcases hF.cl z d with h | h
    · exact Or.inl h
    · right; unfold existsMatrixTrace at hM; linarith)
  rwa [add_sub_cancel] at this

theorem submoduleLeMax_2 (hF : FamImpl C submoduleInProof_94 t k θ) (z : C.V) (d : (C.S z).Dir) (hd : submoduleInProof_94 ((C.S z).δ d) ≠ 0) :
    existsMatrixTrace (C.S z) (submoduleInProof_94 ((C.S z).δ d)) t k ≤ max (submoduleInProof_415 C submoduleInProof_94 t k θ z) θ := by
  have e : submoduleInProof_94 ((C.S z).δ d) = submoduleInProof_94 (C.S z).δ0 + (submoduleInProof_94 ((C.S z).δ d) - submoduleInProof_94 (C.S z).δ0) := by ring
  have nd : (C.S z).finsuppStrictBound (submoduleInProof_94 ((C.S z).δ d)) ≠ 0 := (Valuation.ne_zero_iff _).2 hd
  have filterEqOne := (C.S z).finsuppStrictBound.map_add (submoduleInProof_94 (C.S z).δ0) (submoduleInProof_94 ((C.S z).δ d) - submoduleInProof_94 (C.S z).δ0)
  rw [← e] at filterEqOne
  unfold submoduleInProof_415 existsMatrixTrace
  rcases max_cases ((C.S z).finsuppStrictBound (submoduleInProof_94 (C.S z).δ0)) ((C.S z).finsuppStrictBound (submoduleInProof_94 ((C.S z).δ d) - submoduleInProof_94 (C.S z).δ0)) with ⟨hm, -⟩ | ⟨hm, -⟩
  · rw [hm] at filterEqOne
    by_cases h0 : submoduleInProof_94 (C.S z).δ0 = 0
    · rw [h0, map_zero] at filterEqOne; exact absurd (le_antisymm filterEqOne zero_le') nd
    · rw [if_neg h0]
      have := powLePowLeftSuccLeSuccLe nd ((Valuation.ne_zero_iff _).2 h0) filterEqOne
      exact le_max_of_le_left (by linarith)
  · rw [hm] at filterEqOne
    have aEqZero_2 : (C.S z).finsuppStrictBound (submoduleInProof_94 ((C.S z).δ d) - submoduleInProof_94 (C.S z).δ0) ≠ 0 := fun e0 => by
      rw [e0] at filterEqOne; exact nd (le_antisymm filterEqOne zero_le')
    have l1 := powLePowLeftSuccLeSuccLe nd aEqZero_2 filterEqOne
    rcases hF.cl z d with h | h
    · exact absurd h aEqZero_2
    · exact le_max_of_le_right (by linarith)

theorem submoduleIdentity_130 (hF : FamImpl C submoduleInProof_94 t k θ) {z : C.V} (ht0Impl : t ≠ 0) (htbImpl : t ∈ base)
    (hflatImpl : logLeNatAbs ((C.S z).finsuppStrictBound t) = 0 → ∀ d, primrecSucc ((C.S z).w d t) = 0)
    (hM : θ < submoduleInProof_415 C submoduleInProof_94 t k θ z) (hmax : ∀ z', submoduleInProof_415 C submoduleInProof_94 t k θ z' ≤ submoduleInProof_415 C submoduleInProof_94 t k θ z) :
    (∀ d, lamToNNReal (C.S z) (submoduleInProof_94 (C.S z).δ0) t k d = 0) ∧
      ∀ z' d d', C.Edge ⟨z, d⟩ ⟨z', d'⟩ → submoduleInProof_415 C submoduleInProof_94 t k θ z' = submoduleInProof_415 C submoduleInProof_94 t k θ z := by
  have h0 : submoduleInProof_94 (C.S z).δ0 ≠ 0 := fun h => by unfold submoduleInProof_415 at hM; rw [if_pos h] at hM; exact lt_irrefl _ hM
  have mulBoundInProof_3 : submoduleInProof_415 C submoduleInProof_94 t k θ z = existsMatrixTrace (C.S z) (submoduleInProof_94 (C.S z).δ0) t k := by unfold submoduleInProof_415; rw [if_neg h0]
  rw [mulBoundInProof_3] at hM hmax
  have cd := submoduleIdentity_270 hF h0 hM
  have nd : ∀ d, submoduleInProof_94 ((C.S z).δ d) ≠ 0 := fun d h => by
    have := (cd d).1; rw [h, map_zero] at this; exact h0 ((Valuation.zero_iff _).1 this.symm)
  have pd : ∀ d, existsMatrixTrace (C.S z) (submoduleInProof_94 ((C.S z).δ d)) t k = existsMatrixTrace (C.S z) (submoduleInProof_94 (C.S z).δ0) t k := fun d => by
    unfold existsMatrixTrace; rw [(cd d).1]
  have signIdentity : ∀ d z' d', C.Edge ⟨z, d⟩ ⟨z', d'⟩ → existsMatrixTrace (C.S z') (submoduleInProof_94 ((C.S z).δ d)) t k ≤ existsMatrixTrace (C.S z) (submoduleInProof_94 ((C.S z).δ d)) t k := by
    intro d z' d' he
    have hPowEqDivDiv : (C.S z).δ d = (C.S z').δ d' := (C.edge _ _ he).1
    rw [pd d, hPowEqDivDiv]
    refine (submoduleLeMax_2 hF z' d' (hPowEqDivDiv ▸ nd d)).trans (max_le (hmax z') hM.le)
  have nonneg : ∀ d, 0 ≤ lamToNNReal (C.S z) (submoduleInProof_94 (C.S z).δ0) t k d := fun d => by
    have := valueNonneg_416 C d k (nd d) ht0Impl htbImpl (hF.tm _) hflatImpl (signIdentity d)
      (fun R hR hR' => hF.coeffIffRange R hR _ hR') (fun u hu hu' => hF.pl _ u hu hu')
    unfold lamToNNReal at this ⊢; rwa [(cd d).2 d] at this
  have zero := valueEqZero_910 (C.S z) k nonneg
  refine ⟨zero, fun z' d d' he => le_antisymm (mulBoundInProof_3 ▸ hmax z') ?_⟩
  have hPowEqDivDiv : (C.S z).δ d = (C.S z').δ d' := (C.edge _ _ he).1
  obtain ⟨len, -, e⟩ := lenIdentity C he k (nd d) ht0Impl (hF.tm _) hflatImpl
  have hz0Impl : lamToNNReal (C.S z) (submoduleInProof_94 ((C.S z).δ d)) t k d = 0 := by
    have := zero d; unfold lamToNNReal at this ⊢; rwa [(cd d).2 d]
  rw [hz0Impl, Int.cast_zero, mul_zero, sub_zero, pd d] at e
  have := submoduleLeMax_2 hF z' d' (hPowEqDivDiv ▸ nd d)
  rw [← hPowEqDivDiv, e] at this
  rw [mulBoundInProof_3]
  rcases le_max_iff.1 this with h | h
  · exact h
  · exact absurd h (not_le.2 hM)

theorem valuationConditionEqSubmodule (hF : FamImpl C submoduleInProof_94 t k θ) (ht0Impl : t ≠ 0) (htbImpl : t ∈ base)
    (hflatImpl : ∀ z : C.V, ¬ ValuationCondition_21 C t z → logLeNatAbs ((C.S z).finsuppStrictBound t) = 0 → ∀ d, primrecSucc ((C.S z).w d t) = 0) {z : C.V}
    (hM : θ < submoduleInProof_415 C submoduleInProof_94 t k θ z) (hmax : ∀ z', submoduleInProof_415 C submoduleInProof_94 t k θ z' ≤ submoduleInProof_415 C submoduleInProof_94 t k θ z) {x0 : C.V} (hx0 : ValuationCondition_21 C t x0) :
    ∃ x, ValuationCondition_21 C t x ∧ submoduleInProof_415 C submoduleInProof_94 t k θ x = submoduleInProof_415 C submoduleInProof_94 t k θ z := by
  have key : ∀ y, Relation.ReflTransGen (fun y z : C.V => ∃ d d', C.Edge ⟨y, d⟩ ⟨z, d'⟩) z y →
      (∃ x, ValuationCondition_21 C t x ∧ submoduleInProof_415 C submoduleInProof_94 t k θ x = submoduleInProof_415 C submoduleInProof_94 t k θ z) ∨ submoduleInProof_415 C submoduleInProof_94 t k θ y = submoduleInProof_415 C submoduleInProof_94 t k θ z := by
    intro y hy
    induction hy with
    | refl => exact Or.inr rfl
    | @tail y y' _ hyyImpl ih =>
      rcases ih with h | h
      · exact Or.inl h
      · by_cases hvImpl : ValuationCondition_21 C t y
        · exact Or.inl ⟨y, hvImpl, h⟩
        · obtain ⟨d, d', he⟩ := hyyImpl
          right
          have := (submoduleIdentity_130 hF ht0Impl htbImpl (hflatImpl y hvImpl) (by rw [h]; exact hM) (fun z' => by rw [h]; exact hmax z')).2 y' d d' he
          rw [this, h]
  rcases key x0 (relationGtEdge C _ _) with h | h
  · exact h
  · exact ⟨x0, hx0, h⟩

theorem oneLeSub_2 {t : F} {w : Valuation F Γ} (hw : w ∈ valuationInProof K t) (c : K) : 1 ≤ w (t - ι c) := by
  have e := hw.2 (Polynomial.X - Polynomial.C c)
  have h1 : (1 : ℕ) ∈ (Polynomial.X - Polynomial.C c).support := by
    rw [Polynomial.mem_support_iff, Polynomial.coeff_sub, Polynomial.coeff_X_one, Polynomial.coeff_C,
      if_neg one_ne_zero, sub_zero]; exact one_ne_zero
  have := Finset.le_sup (f := fun n => w (ι ((Polynomial.X - Polynomial.C c).coeff n))) h1
  rw [← e] at this
  simp only [Polynomial.coeff_sub, Polynomial.coeff_X_one, Polynomial.coeff_C, if_neg one_ne_zero, sub_zero,
    map_one, map_sub, Polynomial.aeval_X, Polynomial.aeval_C] at this
  exact this

theorem both (S : DualNumberInProof 2 K F D) {A B : F} {M : ℝ} (hA : A ≠ 0) (phiInProof_4 : logLeNatAbs (S.finsuppStrictBound A) = M) (hM : 0 < M)
    (hB : B = 0 ∨ logLeNatAbs (S.finsuppStrictBound B) ≤ M) (hs : S.finsuppStrictBound (A + B) ≤ 1) : B ≠ 0 ∧ logLeNatAbs (S.finsuppStrictBound B) = M := by
  have maxCoordinateValuation : S.finsuppStrictBound A ≠ 0 := (Valuation.ne_zero_iff _).2 hA
  by_contra hc
  have lt : S.finsuppStrictBound B = 0 ∨ logLeNatAbs (S.finsuppStrictBound B) < logLeNatAbs (S.finsuppStrictBound A) := by
    by_cases b0Impl : B = 0
    · exact Or.inl (by rw [b0Impl, map_zero])
    · right; rcases hB with h | h
      · exact absurd h b0Impl
      · rw [phiInProof_4]; exact lt_of_le_of_ne h fun e => hc ⟨b0Impl, e⟩
  have := (mvPolynomialEqAdjoin S hA lt).1
  rw [this] at hs
  have := valueNonpos_10 maxCoordinateValuation hs
  linarith

theorem analyticAtMatrix {hMap_316 : (F → F) → F} (hF : FamImpl C submoduleInProof_94 t 3 θ) (hF' : FamImpl C hMap_316 t 3 θ) (hθ : θ < 0) (ht0Impl : t ≠ 0)
    (htbImpl : t ∈ base) {x : C.V} (hx : ValuationCondition_21 C t x) {M : ℝ} (hM : 0 < M)
    (hY : ∀ z, submoduleInProof_415 C submoduleInProof_94 t 3 θ z ≤ M) (hY' : ∀ z, submoduleInProof_415 C hMap_316 t 3 θ z ≤ M)
    (hat : submoduleInProof_415 C submoduleInProof_94 t 3 θ x = M ∨ submoduleInProof_415 C hMap_316 t 3 θ x = M)
    (hs : (C.S x).finsuppStrictBound (t ^ 7 * submoduleInProof_94 (C.S x).δ0 + hMap_316 (C.S x).δ0) ≤ 1) : False := by
  set S := C.S x with hS
  have t1 : S.finsuppStrictBound t = 1 := oneIdentity_83 hx
  have analyticAtInProof : logLeNatAbs (S.finsuppStrictBound t) = 0 := by rw [t1, valueEqZero_15]
  have matrixInProof_26 : ∀ d, S.w d t ≠ 0 := fun d => (Valuation.ne_zero_iff _).2 ht0Impl
  have hUnfoldIdentity_30 : ∀ g : F, existsMatrixTrace S g t 3 = logLeNatAbs (S.finsuppStrictBound g) := fun g => by unfold existsMatrixTrace; rw [analyticAtInProof, max_self, mul_zero, sub_zero]
  have submoduleZMod : ∀ (G : (F → F) → F), G S.δ0 ≠ 0 → submoduleInProof_415 C G t 3 θ x = logLeNatAbs (S.finsuppStrictBound (G S.δ0)) := fun G h => by
    unfold submoduleInProof_415; rw [if_neg h, hUnfoldIdentity_30]
  have pairIdentity : ∀ (G : (F → F) → F), G S.δ0 = 0 ∨ logLeNatAbs (S.finsuppStrictBound (G S.δ0)) ≤ submoduleInProof_415 C G t 3 θ x := fun G => by
    by_cases h : G S.δ0 = 0
    · exact Or.inl h
    · exact Or.inr (submoduleZMod G h).ge
  have submoduleIffSubalgebra : ∀ g : F, S.finsuppStrictBound (t ^ 7 * g) = S.finsuppStrictBound g := fun g => by rw [map_mul, map_pow, t1, one_pow, one_mul]
  obtain ⟨ContainsSpecialLinearPtsCondition, FactorsThroughIffModuleFiniteTheory, hSubmodule_29, hSubmodule_33⟩ : submoduleInProof_94 S.δ0 ≠ 0 ∧ logLeNatAbs (S.finsuppStrictBound (submoduleInProof_94 S.δ0)) = M ∧ hMap_316 S.δ0 ≠ 0 ∧ logLeNatAbs (S.finsuppStrictBound (hMap_316 S.δ0)) = M := by
    rcases hat with h | h
    · have h0 : submoduleInProof_94 S.δ0 ≠ 0 := fun e => by unfold submoduleInProof_415 at h; rw [if_pos e] at h; linarith
      have hm : logLeNatAbs (S.finsuppStrictBound (submoduleInProof_94 S.δ0)) = M := by rw [← submoduleZMod _ h0]; exact h
      have := both S (A := t ^ 7 * submoduleInProof_94 S.δ0) (B := hMap_316 S.δ0) (mul_ne_zero (pow_ne_zero _ ht0Impl) h0) (by rw [submoduleIffSubalgebra, hm]) hM
        (by rcases pairIdentity hMap_316 with e | e; exact Or.inl e; exact Or.inr (e.trans (hY' x))) hs
      exact ⟨h0, hm, this⟩
    · have h0 : hMap_316 S.δ0 ≠ 0 := fun e => by unfold submoduleInProof_415 at h; rw [if_pos e] at h; linarith
      have hm : logLeNatAbs (S.finsuppStrictBound (hMap_316 S.δ0)) = M := by rw [← submoduleZMod _ h0]; exact h
      have := both S (A := hMap_316 S.δ0) (B := t ^ 7 * submoduleInProof_94 S.δ0) h0 hm hM
        (by rcases pairIdentity submoduleInProof_94 with e | e
            · exact Or.inl (by rw [e, mul_zero])
            · exact Or.inr (by rw [submoduleIffSubalgebra]; exact e.trans (hY x))) (by rwa [add_comm])
      have ContainsSpecialLinearPtsCondition : submoduleInProof_94 S.δ0 ≠ 0 := fun e => this.1 (by rw [e, mul_zero])
      exact ⟨ContainsSpecialLinearPtsCondition, by rw [← submoduleIffSubalgebra]; exact this.2, h0, hm⟩
  have updateBound : ∀ (G : (F → F) → F), FamImpl C G t 3 θ → G S.δ0 ≠ 0 → logLeNatAbs (S.finsuppStrictBound (G S.δ0)) = M →
      (∀ z, submoduleInProof_415 C G t 3 θ z ≤ M) → ∀ d, 3 * min 0 (primrecSucc (S.w d t)) ≤ primrecSucc (S.w d (G S.δ0)) := by
    intro G hG g0Impl intermediateFieldInProof_7 hGLeMul d
    have hM' : θ < existsMatrixTrace S (G S.δ0) t 3 := by rw [hUnfoldIdentity_30, intermediateFieldInProof_7]; linarith
    have cd := submoduleIdentity_270 hG g0Impl hM'
    have nd : G (S.δ d) ≠ 0 := fun h => by
      have := (cd d).1; rw [h, map_zero] at this; exact g0Impl ((Valuation.zero_iff _).1 this.symm)
    have := minLePrimrecSucc_2 C d 3 nd ht0Impl htbImpl ⟨(hG.tm _).1, (hG.tm _).2.1⟩ analyticAtInProof (fun z' d' he => by
        have hPowEqDivDiv : S.δ d = (C.S z').δ d' := (C.edge _ _ he).1
        rw [hPowEqDivDiv]
        refine (submoduleLeMax_2 hG z' d' (hPowEqDivDiv ▸ nd)).trans (max_le (hGLeMul z') ?_) |>.trans (le_of_eq ?_)
        · linarith
        · rw [← hPowEqDivDiv, hUnfoldIdentity_30, (cd d).1, intermediateFieldInProof_7])
      (fun R hR hR' => hG.coeffIffRange R hR _ hR') (fun u hu hu' => hG.pl _ u hu hu')
    rwa [(cd d).2 d] at this
  have hRatFuncIdentity := updateBound submoduleInProof_94 hF ContainsSpecialLinearPtsCondition FactorsThroughIffModuleFiniteTheory hY
  have hUpdateBoundIdentity := updateBound hMap_316 hF' hSubmodule_29 hSubmodule_33 hY'
  have ackGt : ∀ d, primrecSucc (S.w d (hMap_316 S.δ0)) = 7 * primrecSucc (S.w d t) + primrecSucc (S.w d (submoduleInProof_94 S.δ0)) := by
    intro d
    have a0 : S.w d (t ^ 7 * submoduleInProof_94 S.δ0) ≠ 0 := (Valuation.ne_zero_iff _).2 (mul_ne_zero (pow_ne_zero _ ht0Impl) ContainsSpecialLinearPtsCondition)
    have b0Impl : S.w d (hMap_316 S.δ0) ≠ 0 := (Valuation.ne_zero_iff _).2 hSubmodule_29
    have elimSubmodule : primrecSucc (S.w d (t ^ 7 * submoduleInProof_94 S.δ0)) = 7 * primrecSucc (S.w d t) + primrecSucc (S.w d (submoduleInProof_94 S.δ0)) := by
      rw [map_mul, map_pow, primrecSuccIdentity (pow_ne_zero _ (matrixInProof_26 d)) ((Valuation.ne_zero_iff _).2 ContainsSpecialLinearPtsCondition), primrecSuccIdentity_2 (matrixInProof_26 d)]; push_cast; ring
    rw [← elimSubmodule]
    by_contra hNeInProof
    have la : logLeNatAbs (S.w d (t ^ 7 * submoduleInProof_94 S.δ0)) = M := by rw [S.size, submoduleIffSubalgebra, FactorsThroughIffModuleFiniteTheory]
    have lb : logLeNatAbs (S.w d (hMap_316 S.δ0)) = M := by rw [S.size, hSubmodule_33]
    have hsdImpl : logLeNatAbs (S.w d (t ^ 7 * submoduleInProof_94 S.δ0 + hMap_316 S.δ0)) ≤ 0 := by
      rw [S.size]
      by_cases z0 : t ^ 7 * submoduleInProof_94 S.δ0 + hMap_316 S.δ0 = 0
      · rw [z0, map_zero]; simp [logLeNatAbs]
      · exact valueNonpos_10 ((Valuation.ne_zero_iff _).2 z0) hs
    rcases lt_or_gt_of_ne (show S.w d (t ^ 7 * submoduleInProof_94 S.δ0) ≠ S.w d (hMap_316 S.δ0) from fun e => hNeInProof (by rw [e])) with h | h
    · rw [(S.w d).map_add_eq_of_lt_right h, lb] at hsdImpl; linarith
    · rw [(S.w d).map_add_eq_of_lt_left h, la] at hsdImpl; linarith
  have some : ∃ d, primrecSucc (S.w d t) ≠ 0 := by
    by_contra h
    push_neg at h
    obtain ⟨c, hc⟩ := S.regular t fun d => aLeOne (matrixInProof_26 d) (by rw [S.size, analyticAtInProof]) (by rw [h d])
    exact not_lt.2 (oneLeSub_2 hx c) hc
  have nonneg : ∀ d, 0 ≤ primrecSucc (S.w d (hMap_316 S.δ0)) - 5 * primrecSucc (S.w d t) := fun d => by
    have := hRatFuncIdentity d; have := hUpdateBoundIdentity d; have := ackGt d
    rcases le_total 0 (primrecSucc (S.w d t)) with h | h
    · rw [min_eq_left h] at *; omega
    · rw [min_eq_right h] at *; omega
  have submoduleZMod_11 := S.fin (hMap_316 S.δ0)
  have finiteTypeEqSpec := S.fin t
  have fin : (Function.support fun d => primrecSucc (S.w d (hMap_316 S.δ0)) - 5 * primrecSucc (S.w d t)).Finite := by
    refine (submoduleZMod_11.union finiteTypeEqSpec).subset fun d hd => ?_
    by_contra h
    simp only [Set.mem_union, Set.mem_setOf_eq, not_or, not_not] at h
    exact hd (by simp [h.1, h.2])
  have sum : ∑ᶠ d, (primrecSucc (S.w d (hMap_316 S.δ0)) - 5 * primrecSucc (S.w d t)) = 0 := by
    rw [finsum_sub_distrib submoduleZMod_11 (finiteTypeEqSpec.subset fun d hd => by
        simp only [Function.mem_support, ne_eq] at hd ⊢; exact fun e => hd (by rw [e, mul_zero])),
      ← mul_finsum (fun d => primrecSucc (S.w d t)) (5 : ℤ), S.sum, S.sum]; simp
  obtain ⟨d, hd⟩ := some
  have := single_le_finsum d fin nonneg
  rw [sum] at this
  have := hRatFuncIdentity d; have := hUpdateBoundIdentity d; have := ackGt d
  rcases le_total 0 (primrecSucc (S.w d t)) with h | h
  · rw [min_eq_left h] at *; omega
  · rw [min_eq_right h] at *; omega

theorem submoduleBound_50 {hMap_316 : (F → F) → F} (hF : FamImpl C submoduleInProof_94 t 3 θ) (hF' : FamImpl C hMap_316 t 3 θ) (hθ : θ < 0) (ht0Impl : t ≠ 0)
    (htbImpl : t ∈ base) (hflatImpl : ∀ z : C.V, ¬ ValuationCondition_21 C t z → logLeNatAbs ((C.S z).finsuppStrictBound t) = 0 → ∀ d, primrecSucc ((C.S z).w d t) = 0)
    {x0 : C.V} (hx0 : ValuationCondition_21 C t x0)
    (hs : ∀ x, ValuationCondition_21 C t x → (C.S x).finsuppStrictBound (t ^ 7 * submoduleInProof_94 (C.S x).δ0 + hMap_316 (C.S x).δ0) ≤ 1) :
    ∀ z, submoduleInProof_415 C submoduleInProof_94 t 3 θ z ≤ 0 ∧ submoduleInProof_415 C hMap_316 t 3 θ z ≤ 0 := by
  haveI := C.finite
  haveI : Nonempty C.V := ⟨C.root⟩
  obtain ⟨z, hz⟩ := Finite.exists_max fun z => max (submoduleInProof_415 C submoduleInProof_94 t 3 θ z) (submoduleInProof_415 C hMap_316 t 3 θ z)
  have hY : ∀ z', submoduleInProof_415 C submoduleInProof_94 t 3 θ z' ≤ max (submoduleInProof_415 C submoduleInProof_94 t 3 θ z) (submoduleInProof_415 C hMap_316 t 3 θ z) :=
    fun z' => (le_max_left _ _).trans (hz z')
  have hY' : ∀ z', submoduleInProof_415 C hMap_316 t 3 θ z' ≤ max (submoduleInProof_415 C submoduleInProof_94 t 3 θ z) (submoduleInProof_415 C hMap_316 t 3 θ z) :=
    fun z' => (le_max_right _ _).trans (hz z')
  suffices h : max (submoduleInProof_415 C submoduleInProof_94 t 3 θ z) (submoduleInProof_415 C hMap_316 t 3 θ z) ≤ 0 from fun z' => ⟨(hY z').trans h, (hY' z').trans h⟩
  by_contra hM
  push_neg at hM
  rcases max_choice (submoduleInProof_415 C submoduleInProof_94 t 3 θ z) (submoduleInProof_415 C hMap_316 t 3 θ z) with e | e
  · obtain ⟨x, hx, hxe⟩ := valuationConditionEqSubmodule hF ht0Impl htbImpl hflatImpl (z := z) (by rw [← e]; linarith) (fun z' => by rw [← e]; exact hY z') hx0
    exact analyticAtMatrix hF hF' hθ ht0Impl htbImpl hx hM hY hY' (Or.inl (by rw [hxe, e])) (hs x hx)
  · obtain ⟨x, hx, hxe⟩ := valuationConditionEqSubmodule hF' ht0Impl htbImpl hflatImpl (z := z) (by rw [← e]; linarith) (fun z' => by rw [← e]; exact hY' z') hx0
    exact analyticAtMatrix hF hF' hθ ht0Impl htbImpl hx hM hY hY' (Or.inr (by rw [hxe, e])) (hs x hx)

theorem conv {w : Valuation F Γ} {g t : F} {k : ℕ} (hg : g ≠ 0) (ht : t ≠ 0) (wIdentity_5 : logLeNatAbs (w g) = 0) (tendstoGtAtTop_10 : logLeNatAbs (w t) = 0)
    (ho : k * min 0 (primrecSucc (w t)) ≤ primrecSucc (w g)) : w g ≤ max 1 (w t) ^ k := by
  have genIdentity : w g ≠ 0 := (Valuation.ne_zero_iff _).2 hg
  have matrixInProof_26 : w t ≠ 0 := (Valuation.ne_zero_iff _).2 ht
  rcases le_total 0 (primrecSucc (w t)) with h | h
  · rw [min_eq_left h, mul_zero] at ho
    rw [max_eq_left (aLeOne matrixInProof_26 tendstoGtAtTop_10.le h), one_pow]
    exact aLeOne genIdentity wIdentity_5.le ho
  · rw [min_eq_right h] at ho
    rw [max_eq_right (oneLeA matrixInProof_26 tendstoGtAtTop_10 h)]
    refine (multiplicativeIff genIdentity (pow_ne_zero _ matrixInProof_26)).2 (Or.inr ⟨by rw [subEqCard_2 matrixInProof_26, tendstoGtAtTop_10, wIdentity_5, mul_zero], ?_⟩)
    rw [primrecSuccIdentity_2 matrixInProof_26]; exact ho

theorem submoduleLeMax (hF : FamImpl C submoduleInProof_94 t k θ) (hθ : θ < 0) (ht0Impl : t ≠ 0) (htbImpl : t ∈ base) (hb : ∀ z, submoduleInProof_415 C submoduleInProof_94 t k θ z ≤ 0)
    {x : C.V} (hx : ValuationCondition_21 C t x) (d : (C.S x).Dir) :
    (C.S x).w d (submoduleInProof_94 (C.S x).δ0) ≤ max 1 ((C.S x).w d t) ^ k := by
  have t1 : (C.S x).finsuppStrictBound t = 1 := oneIdentity_83 hx
  have analyticAtInProof : logLeNatAbs ((C.S x).finsuppStrictBound t) = 0 := by rw [t1, valueEqZero_15]
  have hUnfoldIdentity_30 : ∀ g : F, existsMatrixTrace (C.S x) g t k = logLeNatAbs ((C.S x).finsuppStrictBound g) := fun g => by unfold existsMatrixTrace; rw [analyticAtInProof, max_self, mul_zero, sub_zero]
  by_cases g0Impl : submoduleInProof_94 (C.S x).δ0 = 0
  · rw [g0Impl, map_zero]; exact zero_le'
  have hl : logLeNatAbs ((C.S x).finsuppStrictBound (submoduleInProof_94 (C.S x).δ0)) ≤ 0 := by
    have := hb x; unfold submoduleInProof_415 at this; rw [if_neg g0Impl, hUnfoldIdentity_30] at this; exact this
  rcases hl.lt_or_eq with h | h
  · exact (oneStrictBound_2 (S := C.S x) d (zLtOne ((Valuation.ne_zero_iff _).2 g0Impl) h)).le.trans
      (one_le_pow₀ (le_max_left _ _))
  · have hM' : θ < existsMatrixTrace (C.S x) (submoduleInProof_94 (C.S x).δ0) t k := by rw [hUnfoldIdentity_30, h]; exact hθ
    have cd := submoduleIdentity_270 hF g0Impl hM'
    have nd : submoduleInProof_94 ((C.S x).δ d) ≠ 0 := fun e => by
      have := (cd d).1; rw [e, map_zero] at this; exact g0Impl    ((Valuation.zero_iff _).1 this.symm)
    have := minLePrimrecSucc_2 C d k nd ht0Impl htbImpl ⟨(hF.tm _).1, (hF.tm  _).2.1⟩ analyticAtInProof (fun z' d' he => by
        have hPowEqDivDiv : (C.S x).δ d = (C.S z').δ d' := (C.edge _    _ he).1
        rw [hPowEqDivDiv]
        refine (submoduleLeMax_2 hF z' d' (hPowEqDivDiv ▸ nd)).trans (max_le     (hb z') hθ.le) |>.trans (le_of_eq ?_)
        rw [← hPowEqDivDiv, hUnfoldIdentity_30, (cd d).1, h])
      (fun R hR hR' => hF.coeffIffRange R hR _ hR') (fun u hu hu' =>     hF.pl _ u hu hu')
    rw [(cd d).2 d] at this
    exact conv g0Impl ht0Impl (by rw [(C.S x).size, h]) (by rw [(C.S x).size, analyticAtInProof]) this

end Arithmetic.TwoAdicEighthPowers.AlgEtaleCoordinatesCondition
