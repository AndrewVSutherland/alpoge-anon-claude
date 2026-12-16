import P.ArithmeticMiyaokaYau.FunctionDegrees.ExistsPlace
import P.ArithmeticMiyaokaYau.FunctionDegrees.AevalNeZero
noncomputable section
namespace Arithmetic.EffectiveFormImpl
open MvPolynomial FunctionFieldCurves DegreeOfDegreeOfCTheory

theorem fwdAeval : AvoidsCentersCondition_2 := by
  intro hC hNatDegreeLeN hP K _ _ _ u v D hu hvImpl
  refine ⟨⟨fun ⟨P, h1, h2⟩ y hy => valueEqZero_671 hC P h1 h2 D y hy,
    fun H => existsPlace_3 hC hNatDegreeLeN hP u v D hu hvImpl H⟩, ?_⟩
  intro Φ ψ hx
  have hValuationEqOne : Φ.D u = 1 := hx ▸ Φ.hD
  have fwd : ∀ y, aeval ![u, v] (mNePolynomial D y) = 0 →
      aeval ![u, v] (mNePolynomial D fun m => if m.1 < D then (m.1 + 1) * y (m.1 + 1, m.2) else 0) +
        aeval ![u, v] (mNePolynomial D fun m => if m.2 < D then (m.2 + 1) * y (m.1, m.2 + 1) else 0) * Φ.D v = 0 := by
    intro y hy
    have := differentialEqAevalAeval Φ.D ![u, v] (mNePolynomial D y)
    rw [hy, map_zero] at this
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, hValuationEqOne, mul_one] at this
    rw [addEqPderiv, addEqPderiv_2]
    exact this.symm
  constructor
  · rintro rfl; exact fwd
  · intro H
    have hu' : ∀ c : ℂ, u ≠ algebraMap ℂ K c := fun c h => by
      rw [h, Derivation.map_algebraMap] at hValuationEqOne; exact zero_ne_one hValuationEqOne
    obtain ⟨G, hG, hkerImpl, hd1Impl, hd0Impl⟩ := irreducibleLeDegreeOf hC hNatDegreeLeN hP u v (Or.inl hu')
    let y0Impl := fun m : ℕ × ℕ => G.coeff (Finsupp.equivFunOnFinite.symm ![m.1, m.2])
    have he : mNePolynomial D y0Impl = G := hP.gEqInl G D (fun j => by
      fin_cases j
      · exact hd0Impl.trans hvImpl.le
      · exact hd1Impl.trans hu.le)
    have h0 : aeval ![u, v] (mNePolynomial D y0Impl) = 0 := by rw [he]; exact (hkerImpl G).2 dvd_rfl
    have h1 := H y0Impl h0
    have h2 := fwd y0Impl h0
    rw [addEqPderiv_2, he] at h1 h2
    have hNeInProof := aevalNeZero_25 u v (transcendentalInProof_3 hu') hG hkerImpl
    apply mul_left_cancel₀ hNeInProof
    linear_combination h1 - h2

end Arithmetic.EffectiveFormImpl
