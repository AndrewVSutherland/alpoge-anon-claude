import P.CurvesOverFunctionFields.LieDerivativeTraces.ArithmeticConditionCondition

noncomputable section

namespace Arithmetic.FunctionFieldCurves.LieDerivativeTraces

open scoped Classical

namespace HshiftHconstTheory

variable {k F : Type} [Field k] [Field F] [Algebra k F] (X : Frame k F)

theorem lieSubIdentity_2 (n : ℤ) (a : Derivation ℤ F F) (f g : F) : lieSub X n a (f + g) = lieSub X n a f + lieSub X n a g := by
  unfold lieSub
  rw [map_add]
  ring

theorem coeffLeOne {n : ℤ} {z : F} {P : PlaceImpl k F}
    (haddImpl : ∀ i f g, P.aevalEqZero_4 z i (f + g) = P.aevalEqZero_4 z i f + P.aevalEqZero_4 z i g) (i : ℤ) (f g : F) :
    prodGt X n z P i (f + g) = prodGt X n z P i f + prodGt X n z P i g := by
  unfold prodGt
  rw [add_div, haddImpl]

theorem subIdentity_117 {z : F} {P : PlaceImpl k F}
    (haddImpl : ∀ i f g, P.aevalEqZero_4 z i (f + g) = P.aevalEqZero_4 z i f + P.aevalEqZero_4 z i g) (i : ℤ) (f g : F) :
    P.aevalEqZero_4 z i (f - g) = P.aevalEqZero_4 z i f - P.aevalEqZero_4 z i g := by
  have h := haddImpl i (f - g) g
  rw [sub_add_cancel] at h
  rw [h]
  ring

theorem prodGtEqZero {n : ℤ} {z : F} {P : PlaceImpl k F} (hgeImpl : ∀ i f, P.oneLeFinrank i f ↔ ∀ l < i, P.aevalEqZero_4 z l f = 0)
    (hdivImpl : ∀ (n i : ℤ) q, P.oneLeFinrank (i - n * X.K P) q ↔ P.oneLeFinrank i (q / X.D z ^ n)) {M : ℤ} {f : F}
    (hf : P.oneLeFinrank (-(n * X.K P) - M) f) {l : ℤ} (hl : l < -M) : prodGt X n z P l f = 0 := by
  have h := (hdivImpl n (-M) f).1 (by rwa [show -M - n * X.K P = -(n * X.K P) - M by ring])
  exact (hgeImpl _ _).1 h l hl

theorem valuationSubringInProof_66 {n : ℤ} {z : F} {P : PlaceImpl k F}
    (haddImpl : ∀ i f g, P.aevalEqZero_4 z i (f + g) = P.aevalEqZero_4 z i f + P.aevalEqZero_4 z i g)
    (hshift : ∀ (i j : ℤ) f, P.aevalEqZero_4 z i (z ^ j * f) = P.aevalEqZero_4 z (i - j) f)
    (hconst : ∀ i c, P.aevalEqZero_4 z i (algebraMap k F c) = if i = 0 then c else 0)
    (hgeImpl : ∀ i f, P.oneLeFinrank i f ↔ ∀ l < i, P.aevalEqZero_4 z l f = 0)
    (hdivImpl : ∀ (n i : ℤ) q, P.oneLeFinrank (i - n * X.K P) q ↔ P.oneLeFinrank i (q / X.D z ^ n)) (hDz : X.D z ≠ 0)
    {e : ℕ → F} (he : ∀ i j, prodGt X n z P (valuationSubringInProof_2 i) (e j) = if i = j then 1 else 0) (j : ℕ) :
    P.oneLeFinrank (-(n * X.K P)) (e j - z ^ valuationSubringInProof_2 j * X.D z ^ n) := by
  rw [show -(n * X.K P) = 0 - n * X.K P by ring, hdivImpl, hgeImpl]
  intro l hl
  have hl' : l = valuationSubringInProof_2 (-l - 1).toNat := by unfold valuationSubringInProof_2; omega
  have h1 : P.aevalEqZero_4 z (l - valuationSubringInProof_2 j) 1 = if l - valuationSubringInProof_2 j = 0 then 1 else 0 := by simpa using hconst (l - valuationSubringInProof_2 j) 1
  have h2 : P.aevalEqZero_4 z l (e j / X.D z ^ n) = if (-l - 1).toNat = j then 1 else 0 := by
    have h := he (-l - 1).toNat j
    unfold prodGt at h
    rwa [← hl'] at h
  rw [sub_div, mul_div_assoc, div_self (zpow_ne_zero n hDz), subIdentity_117 haddImpl, hshift, h1, h2]
  split_ifs with ha hb hb <;> first | (exfalso; unfold valuationSubringInProof_2 at *; omega) | simp

end HshiftHconstTheory

open HshiftHconstTheory in
theorem hliftFMembership : DerivationConditionCondition_2 := by
  intro hL hC hO k F _ _ _ _ X d a D D' z z' N N' hlift fMembership hsub hN hz hz'
  have hnew : ∀ P ∈ D', P ∉ D → P.oneLeFinrank 0 (a (z' P)) := by
    intro P hP hdInProof
    have hp := P.evalIdentity_6 hL.ratFunc_3
    refine (((hO k F X d a hlift).2 P P.aevalIff_4 hp).2.1 (fMembership.2 P hdInProof) (z' P)).1 (Or.inr ?_)
    rw [hz' P hP]
    norm_num
  refine ⟨⟨fun P hP => ⟨hz' P hP, ?_⟩, fun P hP => fMembership.2 P fun h => hP (hsub h)⟩, ?_⟩
  · by_cases hdInProof : P ∈ D
    · rw [hz P hdInProof]
      exact P.leTransInProof (by omega) (fMembership.1 P hdInProof).2
    · exact P.leTransInProof (by omega) (hnew P hP hdInProof)
  intro n e e' r q τ he hpe hq hτ
  have hV : ∀ P ∈ D', ∀ f, P.oneLeFinrank (-(n * X.K P)) f → ∀ l < -((if P ∈ D then N else 0 : ℕ) : ℤ),
      prodGt X n (z' P) P l (lieSub X n a f) = 0 := by
    intro P hP f hf l hl
    obtain ⟨-, -, -, -, hgeImpl, -, -, -, hdivImpl, -⟩ := hC k F X P (z' P) (hz' P hP)
    obtain ⟨h1, h2, -, -⟩ := (hO k F X d a hlift).2 P (z' P) (hz' P hP)
    by_cases hdInProof : P ∈ D
    · simp only [hdInProof, ↓reduceIte] at hl
      exact prodGtEqZero X hgeImpl hdivImpl ((h1 N (by rw [hz P hdInProof]; exact (fMembership.1 P hdInProof).2) _ f hf).2 n) hl
    · simp only [hdInProof, ↓reduceIte, Nat.cast_zero] at hl
      exact prodGtEqZero X hgeImpl hdivImpl (M := 0) (by rw [sub_zero]; exact (h2 (hnew P hP hdInProof) f).2 n hf) hl
  have hW : ∀ P ∈ D', ∀ j : ℕ, (if P ∈ D then N else 0) ≤ j →
      prodGt X n (z' P) P (valuationSubringInProof_2 j) (lieSub X n a (e' P j)) - P.aevalEqZero_4 (z' P) 1 (a (z' P)) * ((valuationSubringInProof_2 j + n : ℤ) : k) = 0 := by
    intro P hP j hj
    obtain ⟨haddImpl, -, hshift, hconst, hgeImpl, -, -, -, hdivImpl, -⟩ := hC k F X P (z' P) (hz' P hP)
    have hDz := X.valueNeZero_19 hL.ratFunc hL.frameCondition hL.derivationCondition P (hz' P hP)
    have hreg := valuationSubringInProof_66 X haddImpl hshift hconst hgeImpl hdivImpl hDz (fun i j => ((hpe P hP) j).2 i) j
    have hsplit : e' P j = (e' P j - z' P ^ valuationSubringInProof_2 j * X.D (z' P) ^ n) + z' P ^ valuationSubringInProof_2 j * X.D (z' P) ^ n := by ring
    rw [hsplit, HshiftHconstTheory.lieSubIdentity_2, coeffLeOne X haddImpl, hV P hP _ hreg _ ?_,
      ((hO k F X d a hlift).2 P (z' P) (hz' P hP)).2.2.2 n (valuationSubringInProof_2 j) (valuationSubringInProof_2 j)]
    · simp
    · unfold valuationSubringInProof_2
      split_ifs at hj ⊢ <;> omega
  have hqr : ∀ (i : Fin r) (P : PlaceImpl k F), P.oneLeFinrank (-(n * X.K P)) (q i) := fun i P => by
    have h := (hL.placeCondition k F (n • X.K + 0) (q i)).1 (hq i) P
    simpa [Finsupp.smul_apply] using h
  have hrange : Finset.range N ⊆ Finset.range N' := fun j hj =>
    Finset.mem_range.2 ((Finset.mem_range.1 hj).trans_le hN.le)
  obtain ⟨m, hm1, hm2Impl⟩ := hτ
  unfold ProdGtLieSubCondition MatrixRangeCondition_2
  beta_reduce at hm1 hm2Impl ⊢
  refine ⟨m, fun i => (hm1 i).trans ?_, hm2Impl.trans ?_⟩
  · congr 1
    calc ∑ x ∈ D, ∑ j ∈ Finset.range N, prodGt X n (z x) x (valuationSubringInProof_2 j) (lieSub X n a (q i)) • e x j
        = ∑ x ∈ D, ∑ j ∈ Finset.range N, prodGt X n (z' x) x (valuationSubringInProof_2 j) (lieSub X n a (q i)) • e' x j :=
          Finset.sum_congr rfl fun x hx => by rw [hz x hx, he x hx]
      _ = ∑ x ∈ D, ∑ j ∈ Finset.range N', prodGt X n (z' x) x (valuationSubringInProof_2 j) (lieSub X n a (q i)) • e' x j :=
          Finset.sum_congr rfl fun x hx => Finset.sum_subset hrange  fun j _ hAddLeN => by
            rw [hV x (hsub hx) _ (hqr i x) _ (by simp only [hx, ↓reduceIte]; simp at hAddLeN; unfold valuationSubringInProof_2; omega),
              zero_smul]
      _ = _ := Finset.sum_subset hsub fun x hx hxD => Finset.sum_eq_zero fun j _ => by
            rw [hV x hx _ (hqr i x) _ (by simp only [hxD, ↓reduceIte, Nat.cast_zero]; unfold valuationSubringInProof_2; omega), zero_smul]
  · congr 1
    calc ∑ x ∈ D, ∑ j ∈ Finset.range N, (prodGt X n (z x) x (valuationSubringInProof_2 j) (lieSub X n a (e x j)) -
          x.aevalEqZero_4 (z x) 1 (a (z x)) * ((valuationSubringInProof_2 j + n : ℤ) : k))
        = ∑ x ∈ D, ∑ j ∈ Finset.range N, (prodGt X n (z' x) x (valuationSubringInProof_2 j) (lieSub X n a (e' x j)) -
          x.aevalEqZero_4 (z' x) 1 (a (z' x)) * ((valuationSubringInProof_2 j + n : ℤ) : k)) :=
          Finset.sum_congr rfl fun x hx => by rw [hz x hx, he x hx]
      _ = ∑ x ∈ D, ∑ j ∈ Finset.range N', (prodGt X n (z' x) x (valuationSubringInProof_2 j) (lieSub X n a (e' x j)) -
          x.aevalEqZero_4 (z' x) 1 (a (z' x)) * ((valuationSubringInProof_2 j + n : ℤ) : k)) :=
          Finset.sum_congr rfl fun x hx => Finset.sum_subset hrange  fun j _ hAddLeN =>
            hW x (hsub hx) j (by simp only [hx, ↓reduceIte]; simpa using hAddLeN)
      _ = _ := Finset.sum_subset hsub fun x hx hxD => Finset.sum_eq_zero fun j _ =>
            hW x hx j (by simp only [hxD, ↓reduceIte]; omega)

end Arithmetic.FunctionFieldCurves.LieDerivativeTraces
