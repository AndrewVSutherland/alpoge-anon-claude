import P.EffectiveAbelianVarieties.QExpansionSystems.MatrixElimCondition

namespace ExplicitAbelianVarieties

open ThetaCharacteristics.K Matrix Complex

section
variable {ν : Type} [Fintype ν] [DecidableEq ν]

def matrixInProof_232 (U : GL ν ℤ) (Y : Matrix ν ν ℝ) : Matrix ν ν ℝ :=
  ((U : Matrix ν ν ℤ).map (↑))ᵀ * Y * (U : Matrix ν ν ℤ).map (↑)

noncomputable def hermiteInProof_2 (Ω : Matrix ν ν ℂ) (x : ν → ℝ) : ℝ := x ⬝ᵥ Ω.map im *ᵥ x

noncomputable def hermiteInProof (Ω : Matrix ν ν ℂ) : ℝ := ∑ i, (Ω i i).im

def HermiteCondition (K : ℕ) (Ω : Matrix ν ν ℂ) : Prop := ∀ x : ν → ℝ, ∑ i, x i ^ 2 ≤ K * hermiteInProof_2 Ω x

def ExpCondition (p : (ν → ℝ) → ℂ) : Prop := ∀ x, ‖p x‖ ≤ Real.exp (∑ i, |x i|)

noncomputable def hermiteInProof_5 (Ω : Matrix ν ν ℂ) (s x : ν → ℝ) : ℂ := ex (ofRealIdentity x ⬝ᵥ Ω *ᵥ ofRealIdentity x + 2 * (ofRealIdentity x ⬝ᵥ ofRealIdentity s))

noncomputable def hermiteInProof_3 (N : ℕ) (Ω : Matrix ν ν ℂ) (s v : ν → ℝ) (p : (ν → ℝ) → ℂ) : ℂ :=
  ∑' n : ν → ℤ, p (fun i => v i + N * n i) * hermiteInProof_5 Ω s fun i => v i + N * n i

noncomputable def hermiteInProof_4 (Ω : Matrix ν ν ℂ) (a : V ν) (p : (ν → ℝ) → ℂ) : ℂ :=
  ex (-(ofRealIdentity a.1 ⬝ᵥ ofRealIdentity a.2)) * hermiteInProof_3 1 Ω a.2 a.1 p

end

variable {g : ℕ}

noncomputable def matrixInProof_321 (Y : Matrix (Fin (g + 1)) (Fin (g + 1)) ℝ) : Matrix (Fin g) (Fin g) ℝ :=
  of fun i j => Y i.succ j.succ - Y 0 i.succ * Y 0 j.succ / Y 0 0

structure MatrixSizeFormHermiteData (Y : Matrix (Fin g) (Fin g) ℝ) : Prop where
  size : ∀ i j, |Y i j| ≤ g * Y j j
  form : ∀ x : Fin g → ℝ, ∑ i, Y i i * x i ^ 2 ≤ (g + 1).factorial * (x ⬝ᵥ Y *ᵥ x)

structure MatrixIsSymmHermiteHermiteData (Ω : Matrix (Fin g) (Fin g) ℂ) : Prop where
  symm : Ω.IsSymm
  hLe_34 : ∀ i j, |(Ω i j).re| ≤ 1 / 2
  addLeTop : ∀ i, 1 / 2 ≤ (Ω i i).im
  hermite : MatrixSizeFormHermiteData (Ω.map im)

def factorialInProof (g : ℕ) : ℕ := 2 ^ (g + 4) * (g + 2).factorial

end ExplicitAbelianVarieties
