module
public import P.NumberFieldHouses.IdealNormBounds.HTFinsumNonneg

@[expose] public section

noncomputable section
namespace Arithmetic
open modularFormCard

section Calculus
variable {α : Type} [Primcodable α] {f g : α → ℕ}
theorem coeffIdentity (hf : Computable f) (hg : Computable g) : Computable fun a => f a + g a :=
  Primrec.nat_add.to_comp.comp hf hg
theorem coeffMemW (hf : Computable f) (hg : Computable g) : Computable fun a => f a * g a :=
  Primrec.nat_mul.to_comp.comp hf hg
theorem computableGtPow (hf : Computable f) (hg : Computable g) : Computable fun a => f a ^ g a :=
  (Primrec₂.unpaired'.1 Nat.Primrec.pow).to_comp.comp hf hg
theorem computableGtC (c : ℕ) : Computable fun _ : α => c := Computable.const c

theorem computableGt_47 {d t : α → ℕ} (hd : Computable d) (ht : Computable t) : Computable fun a => lamIdentityMatrix (d a) (t a) :=
  coeffMemW (coeffMemW (computableGtC 22) (coeffIdentity ht (computableGtC 2))) (computableGtPow (computableGtC 2) (coeffIdentity hd (computableGtC 2)))
theorem computableGtLamIdentity (s : ℕ) {d t : α → ℕ} (hd : Computable d) (ht : Computable t) : Computable fun a => lamIdentity s (d a) (t a) :=
  coeffMemW (coeffMemW (computableGtC (40 * (s + 1))) (coeffIdentity ht (computableGtC 2))) (computableGtPow (computableGtC 2) (coeffIdentity hd (computableGtC 2)))
theorem computableGt_35 (s : ℕ) {d r l m κ : α → ℕ} (hd : Computable d) (hr : Computable r) (hl : Computable l)
    (hm : Computable m) (hκ : Computable κ) : Computable fun a => powEqMul (d a) (r a) s (l a) (m a) (κ a) :=
  coeffMemW (coeffMemW (coeffMemW (computableGtC 100) hd) (computableGtPow hr (computableGtC 4)))
    (coeffIdentity (coeffMemW (coeffMemW (computableGtC 8) (computableGtPow (coeffIdentity hm (computableGtC 1)) (computableGtC 2))) (coeffIdentity (coeffIdentity hl (computableGtC s)) (computableGtC 1)))
      (coeffMemW (computableGtPow (coeffMemW (computableGtC 8) hd) (coeffIdentity hd (computableGtC 1))) (coeffIdentity hκ (computableGtC 1))))
theorem computableGtMatrix_2 {cF : ℕ → ℕ → ℕ} (hc : Computable₂ cF) {d t J Q : α → ℕ} (hd : Computable d) (ht : Computable t)
    (hJImpl : Computable J) (hQ : Computable Q) : Computable fun a => matrixInProof_63 cF (d a) (t a) (J a) (Q a) :=
  coeffIdentity (coeffIdentity (coeffIdentity (coeffMemW (computableGt_47 hd ht) (hc.comp hd (computableGt_47 hd ht))) hJImpl) hQ) (computableGtC 1)
end Calculus

theorem abcStatementComputableRelativeAbc_7 {constantSizeCImpl blockSizeImpl : ℕ → ℕ} {cF : ℕ → ℕ → ℕ} (mvPolynomialBound : Computable constantSizeCImpl) (isAdicCompleteSpan : Computable blockSizeImpl)
    (cc : Computable₂ cF) (hM : ComputableMonotoneCondition_4) (hE : ComputableCondition_25) (hC : CardConstantSizeCCondition constantSizeCImpl) (hO : BlockSizeCardCondition blockSizeImpl)
    (hF : NumberFieldLmulCharpolyCondition cF) (hA : CardPrimeCondition) (hG : MaxCandidateOrderCondition) : AbcStatement.ComputableRelativeAbc := by
  obtain ⟨B, cBImpl, mBImpl, hB⟩ := hM
  obtain ⟨s, memSupportIffCoeffSum, kf, cm, matrixInProof_23, hs⟩ := hE
  let k : ℕ → ℕ → ℕ := fun d t => powEqMul d (lamIdentityMatrix d t) s (lamIdentity s d t) (memSupportIffCoeffSum (lamIdentity s d t)) (kf (lamIdentity s d t))
  have cl := computableGtLamIdentity s (Computable.fst (α := ℕ) (β := ℕ)) Computable.snd
  have hk : Computable fun a : ℕ × ℕ => k a.1 a.2 :=
    computableGt_35 s Computable.fst (computableGt_47 Computable.fst Computable.snd) cl (cm.comp cl) (matrixInProof_23.comp cl)
  have h1 : Computable fun a : ℕ × ℕ => blockSizeImpl (k a.1 a.2) := isAdicCompleteSpan.comp hk
  have h2 : Computable fun a : ℕ × ℕ => constantSizeCImpl (blockSizeImpl (k a.1 a.2)) := mvPolynomialBound.comp h1
  have h3 : Computable fun a : ℕ × ℕ => B (constantSizeCImpl (blockSizeImpl (k a.1 a.2))) := cBImpl.comp h2
  refine ⟨fun d t => matrixInProof_63 cF d t ((B (constantSizeCImpl (blockSizeImpl (k d t))) + B (constantSizeCImpl (blockSizeImpl (k d t))) + 1) * constantSizeCImpl (blockSizeImpl (k d t)))
    (((B (constantSizeCImpl (blockSizeImpl (k d t))) + 1) * constantSizeCImpl (blockSizeImpl (k d t)) + 1) * blockSizeImpl (k d t)),
    computableGtMatrix_2 cc Computable.fst Computable.snd (coeffMemW (coeffIdentity (coeffIdentity h3 h3) (computableGtC 1)) h2)
      (coeffMemW (coeffIdentity (coeffMemW (coeffIdentity h3 (computableGtC 1)) h2) (computableGtC 1)) h1), fun d t => ?_⟩
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · exact mvPolynomialEqZero_2 _ _
  obtain ⟨𝒯, hT, h⟩ := existsConstantSizeCBlockSize hC hO hF hA hG hd (hs (lamIdentity s d t))
  exact h _ _ fun T hT' => (hB T (hT T hT').1).mono (mBImpl (hT T hT').2) (mBImpl (hT T hT').2)

end Arithmetic
