import P.PureShimuraVarieties.RootsAndWeights.CanonicalHeights

set_option autoImplicit false
noncomputable section
namespace PureShimura.MinusculeWeights
open Matrix Finset
variable {r : ℕ} {A : Matrix (Fin r) (Fin r) ℤ} {ϖ u v m : submoduleZMod_13 r} {s : Finset (submoduleZMod_13 r)} {col I : Finset (Fin r)} {i : Fin r}
variable {𝓜 submoduleZMod_168 : Set (submoduleZMod_13 r)} {I' : Fin 2 → Finset (Fin r)} {β : Finset (submoduleZMod_13 r)} (a : 𝓜 ⊆ submoduleZMod_168) (b : ∀ μ ∈ submoduleZMod_168, μ ∈ 𝓜 ∨ -μ ∈ 𝓜)
include b
theorem pm {P : submoduleZMod_13 r → Prop} (h : ∀ μ ∈ 𝓜, P μ) (k : ∀ μ, P (-μ) → P μ) : ∀ μ ∈ submoduleZMod_168, P μ :=
  fun μ m => (b μ m).elim (h μ) fun e => k μ (h _ e)
include a
theorem MvPolynomialTotalDegreeCondition.pm (t : MvPolynomialTotalDegreeCondition A 𝓜 I I' β) : MvPolynomialTotalDegreeCondition A submoduleZMod_168 I I' β := ⟨t.sub, fun v m => (t.aevalIdentity_12 v m).imp_right (And.imp_left fun h =>
  MinusculeWeights.pm b h (by simp)), fun i v => MinusculeWeights.pm b (t.subMembership i v) (by simp), fun v => MinusculeWeights.pm b (t.tr v) fun μ => by
    rw [dotProduct_neg, neg_ne_zero]; exact id, fun i => (t.nd i).imp fun _ => And.imp_left (a ·)⟩
theorem MatrixInProof.pm (t : MatrixInProof A 𝓜) : MatrixInProof A submoduleZMod_168 :=
  let ⟨ϖ, s, col, I', β, π, t⟩ := t
  ⟨ϖ, s, col, I', β, π, t.ws, t.addBound_2.pm a b, MinusculeWeights.pm b t.mu fun μ ⟨h, n, k⟩ => ⟨by simpa using h, -n - 1, fun i m u v => by
    have := k i m u v
    rw [dotProduct_neg] at this
    omega⟩, t.cd, t.pr, t.cr, fun i => let ⟨n, g, β', c, d⟩ := t.withLpEqStar i
      ⟨n, g, β', c.pm a b, d.aevalIff_3, d.ex, d.sep, MinusculeWeights.pm b d.iso fun μ => by simp only [dotProduct_neg, neg_inj]; exact id⟩⟩

end PureShimura.MinusculeWeights
