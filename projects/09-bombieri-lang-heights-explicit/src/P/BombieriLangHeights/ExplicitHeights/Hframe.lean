module
public import P.BombieriLangHeights.ExplicitHeights.Regular

@[expose] public section

noncomputable section
namespace Arithmetic.ExplicitHeights.PairConditionValuationCondition

open AbcStatement MvPolynomial Arithmetic.V Arithmetic.V.EffectiveForm

theorem boundedDegree {σ : Type} {g g' : ℕ} (h : g ≤ g') {p : MvPolynomial σ ℤ} (hp : Bounded g p) :
    Bounded g' p := by
  exact ⟨hp.1.trans h, hp.2.trans (Nat.pow_le_pow_right (by norm_num) h)⟩

theorem quotOfSize {τ K : Type} [CommRing K] {g g' : ℕ} (h : g ≤ g') {w : τ → K} {x : K}
    (hx : QuotOfSize g w x) : QuotOfSize g' w x := by
  obtain ⟨a, b, ha, hb, hNeInProof, heq⟩ := hx
  exact ⟨a, b, boundedDegree h ha, boundedDegree h hb, hNeInProof, heq⟩

private theorem exceptionalInProof {σ F : Type} [CommRing F] {e e' : ℕ} (h : e ≤ e') {t : σ → F}
    (ht : Exceptional e t) : Exceptional e' t := by
  obtain ⟨H, hH, hb, hz⟩ := ht
  exact ⟨H, hH, boundedDegree h hb, hz⟩

theorem hsizeExceptional {g g' : ℕ} (h : g ≤ g') {P : Pair} {T : Fin P.n → Fin (P.M + 1)}
    {m k N : ℕ} {f : Fin N → P.K} (hf : QuotOfSizeMatrixDetCondition g P T m k f) : QuotOfSizeMatrixDetCondition g' P T m k f := by
  obtain ⟨⟨hM, hind, halg, hg⟩, hsize, hq⟩ := hf
  exact ⟨⟨hM.trans h, hind, fun b => exceptionalInProof h (halg b), fun j => boundedDegree h (hg j)⟩,
    hsize.trans h, fun i => quotOfSize h (hq i)⟩

theorem hframeInProof {g g' : ℕ} (h : g ≤ g') {P : Pair} {m k N : ℕ} {f : Fin N → P.K}
    (hf : TagMatrixIccData g P m k f) : TagMatrixIccData g' P m k f := by
  obtain ⟨t, ht, u, hu, hframe⟩ := hf
  exact ⟨t, ht.trans h, u, fun l => quotOfSize h (hu l), hframe⟩

end Arithmetic.ExplicitHeights.PairConditionValuationCondition
