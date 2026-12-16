module

public import P.ThetaNullHeights.PDerivationLifts.ArithmeticAbelianHeightsCondition

@[expose] public section

namespace Arithmetic.AbelianHeights.PDerivationLifts

open Matrix

theorem mvPolynomialBase_4 : MatrixConditionCondition_11 := by
  intro hJImpl hT hL hI p _ g n n' r ι B S R K B' S' R' K' J L σ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
    𝒟 onBaseInProof φ μ μ' u v f W F δ frameDim ϖ δ' formsInProof_11 β γ hr hc hδ hF hLe_2 valuationAlgebraMap_7
  set w := φ.mvPolynomialInProof_36 (𝒟.base W) ^ p with hw
  let Φ : onBaseInProof.formsImpl →ₗ[R'] L → R' := LinearMap.pi fun l => μ'.form l
  have hΦ : ∀ ω, μ'.finrankEqLogHeight (RingHom.id R') ω = Φ ω := fun _ => rfl
  have hvalImpl : ∀ ω, μ.finrankEqLogHeight φ.mvPolynomialInProof_36 ω = v • Φ (φ.push ω) := by
    intro ω; ext l; simp [BaseRedAlgebraMapOnFunData.FuncFormFormsOnFunData.finrankEqLogHeight, hc.2, Φ]
  have hdiff : ∀ j, μ.finrankEqLogHeight φ.mvPolynomialInProof_36 (𝒟.formsInProof (μ.func j)) =
      (v * u) • μ'.finrankEqLogHeight (RingHom.id R') (onBaseInProof.formsInProof (μ'.func j)) := by
    intro j
    have hz : (⟨φ.onFun (μ.func j), φ.onFunMembership (μ.func j).2⟩ : onBaseInProof.specialisesLeLogHeight n) =
        u • μ'.func j := Subtype.ext (hc.1 j)
    rw [hvalImpl, φ.pushEqForms, hz, map_smul, map_smul, hΦ, smul_smul]
  have hdec : ∀ b, w * δ' b = φ.mvPolynomialInProof_36 (F.partInProof_2 p 𝒟.base δ b) +
      ∑ i, δ' (f i) * φ.mvPolynomialInProof_36 (F.partInProof p 𝒟.base i b) := fun b => by
    simpa using (hJImpl p B R σ f W F 𝒟.base δ hδ).2.2.2.2 R' φ.mvPolynomialInProof_36 1 δ' hLe_2 b
  have hT' := hT p g n n' ι B S R K B' S' R' K' (Option σ) 𝒟 onBaseInProof φ
    (fun i => i.elim (𝒟.base W ^ p) fun _ => 0)
    (fun i => i.elim (F.partInProof_2 p 𝒟.base δ) (F.partInProof p 𝒟.base))
    (fun i => i.elim frameDim ϖ) 1 δ' formsInProof_11 (fun i => i.elim 1 fun s => δ' (f s)) w
    (fun i => by cases i; exacts [hF.1, hF.2 _]) valuationAlgebraMap_7 (by simp [Fintype.sum_option, hw])
    (fun b => by simp [Fintype.sum_option, hdec b])
  set U : Fin g → L → R' := fun a => Φ (φ.push (frameDim a)) + ∑ s, δ' (f s) • Φ (φ.push (ϖ s a))
  set N : Matrix (Fin g) (Fin g) R' := Matrix.of fun c a => w * φ.matrix c a ^ p
  have hmem : ∀ a, U a - (fun a => ∑ c, N c a • μ'.finrankEqLogHeight (RingHom.id R') (formsInProof_11 c)) a ∈
      Submodule.span R' (Set.range fun z => μ'.finrankEqLogHeight (RingHom.id R') (onBaseInProof.formsInProof z)) := by
    intro a
    obtain ⟨z, hz⟩ := hT' a
    have h1 : ∑ c, N c a • Φ (formsInProof_11 c) = U a + Φ (onBaseInProof.formsInProof z) := by
      simpa [N, U, Fintype.sum_option, map_sum, map_smul, mul_smul, Finset.smul_sum]
        using congrArg Φ hz
    simp only [hΦ, h1, sub_add_cancel_left]
    exact Submodule.neg_mem _ (Submodule.subset_span ⟨z, rfl⟩)
  have hcol : MvPolynomial.eval₂ φ.mvPolynomialInProof_36 (fun i => δ' (f i)) (μ.polynomial β γ frameDim ϖ) =
      v ^ g * (v * u) ^ r * μ'.matrixInProof_156 (RingHom.id R') β γ U := by
    have hM : (Matrix.of fun i j : Fin g ⊕ Fin r => Sum.elim
        (fun a => μ.finrankEqLogHeight φ.mvPolynomialInProof_36 (frameDim a) + ∑ s, δ' (f s) • μ.finrankEqLogHeight φ.mvPolynomialInProof_36 (ϖ s a))
        (fun b => μ.finrankEqLogHeight φ.mvPolynomialInProof_36 (𝒟.formsInProof (μ.func (β b)))) j (γ i)) =
        Matrix.of fun i j => Sum.elim (fun _ => v) (fun _ => v * u) j *
          Matrix.of (fun i j : Fin g ⊕ Fin r => Sum.elim U
            (fun b => μ'.finrankEqLogHeight (RingHom.id R') (onBaseInProof.formsInProof (μ'.func (β b)))) j (γ i))
            i j := by
      ext i (a | b)
      · simp [U, hvalImpl, Finset.mul_sum, mul_add, mul_left_comm]
      · simp [hdiff]
    rw [BaseRedAlgebraMapOnFunData.FuncFormFormsOnFunData.mvPolynomialEqMatrix, BaseRedAlgebraMapOnFunData.FuncFormFormsOnFunData.matrixInProof_156, hM, det_mul_row,
      Fintype.prod_sum_type]
    simp [BaseRedAlgebraMapOnFunData.FuncFormFormsOnFunData.matrixInProof_156]
  have hdetImpl : N.det = w ^ g * φ.matrix.det ^ p := by
    have : N = w • (frobenius R' p).mapMatrix φ.matrix := by ext c a; simp [N, frobenius_def]
    rw [this, det_smul, Fintype.card_fin, ← RingHom.map_det, frobenius_def]
  rw [hcol, hI g n n' r ι B' S' R' K' J L R' onBaseInProof μ' (RingHom.id R') β γ U _ hr hmem, hL, hdetImpl, hw,
    ← pow_mul]
  ring

end Arithmetic.AbelianHeights.PDerivationLifts
