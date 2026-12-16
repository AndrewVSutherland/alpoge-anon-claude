import P.EffectiveAbelianVarieties.TraceHeightBounds.FactorialComputableCondition

namespace ExplicitAbelianVarieties

open IsLeftHeightTheory ComputableAlgebraicNumbers.affineHeightIdeal

open private computableGtBound from P.EffectiveAbelianVarieties.RationalPeriodLattices.MvPolynomial2

variable {e C : ℕ → ℕ → ℕ} {α : Type} [Primcodable α] {g N d k r : α → ℕ}

theorem computableGtBound_5 (he : Computable₂ e) : Computable₂ fun k n => bound (e k) n := by
  have hs : Computable₂ fun k n => polynomialIdentity_2 (e k) n := by
    obtain ⟨f, hf, efImpl⟩ : ∃ f : ℕ × ℕ → ℕ, Computable f ∧ ∀ k n, e k n = f (k, n) := ⟨_, he, fun _ _ => rfl⟩
    simp only [Computable₂, polynomialIdentity_2, efImpl]
    fun_prop
  exact iterate (h := fun (x : ℕ × ℕ) n => polynomialIdentity_2 (e x.1) n) (n := fun x => x.2 + 1) (g := fun x => x.2)
    (hs.comp (Computable.fst.comp .fst) .snd) (Computable.succ.comp .snd) .snd

theorem computableSum : Computable sumInProof_2 := computableGtSum (map computableGtPow_2 (computableGt_3 .snd))

theorem computableInProof_46 : Computable computableInProof_4 := by
  unfold computableInProof_4
  fun_prop

variable (hg : Computable g) (hN : Computable N)
include hg hN

theorem computableGt_84 (hk : Computable k) : Computable fun x => negOneSmul (g x) (N x) (k x) := by
  unfold negOneSmul
  fun_prop

theorem computableGt_256 (hk : Computable k) : Computable fun x => depthBoundDepth (k x) (g x) (N x) := by
  unfold depthBoundDepth
  fun_prop

theorem computableGt_283 (hd : Computable d) : Computable fun x => factorialInProof_141 (g x) (N x) (d x) := by
  unfold factorialInProof_141
  fun_prop

theorem computableGt_65 (hd : Computable d) : Computable fun x => denseComputable (g x) (N x) (d x) := by
  have hk := computableInProof_3.comp hg hN
  unfold denseComputable denseInProof_10
  exact add (mul hd (add (add (mul (add (computableGt_256 hg hN hk) (.const 1)) hk) (.const 1))
    (computableInProof_46.comp hd))) (.const 1)

theorem computableGt_90 (hr : Computable r) : Computable fun x => denseInProof_8 (g x) (N x) (r x) := by
  have hk := computableInProof_3.comp hg hN
  unfold denseInProof_8
  exact add (add (add (add (computableGt_256 hg hN hk) (mul hr (pow hN (mul (.const 2) hg)))) hr) hk) (.const 1)

theorem computableGtBound_4 (he : Computable₂ e) (hk : Computable k) (hr : Computable r) :
    Computable fun x => boundInProof_2 (e (k x)) (g x) (N x) (r x) := by
  have : Computable fun x => (N x ^ (2 * g x) + 1) * denseInProof (g x) (N x) := by
    unfold denseInProof
    fun_prop
  unfold boundInProof_2
  exact add ((computableGtBound_5 he).comp hk (computableGt_90 hg hN hr)) this

theorem computableGt_185 (hd : Computable d) (hk : Computable k) :
    Computable fun x => sumInProof_10 (g x) (N x) (d x) (k x) := by
  have : Computable fun x => 3 ^ (1 + k x * 2 + 4 ^ g x * d x + d x) := by fun_prop
  unfold sumInProof_10
  exact add hk (mul (add (.const 1) hk)
    (pow (computableGt_84 hg hN (add (.const 1) (computableSum.comp this))) (.const 2)))

theorem computableGt_26 (he : Computable₂ e) (hC : Computable₂ C) (hd : Computable d) :
    Computable fun x => sumRangeBound e C (g x) (N x) (d x) := by
  refine computableGt_185 hg hN hd ?_
  obtain ⟨r, hr, erImpl⟩ : ∃ r, Computable r ∧ ∀ x, denseComputable (g x) (N x) (d x) = r x :=
    ⟨_, computableGt_65 hg hN hd, fun _ => rfl⟩
  obtain ⟨c, hc, polynomialEqMvPolynomial⟩ : ∃ c, Computable c ∧ ∀ x, systemInProof_4 (g x) (N x) = c x :=
    ⟨_, Computable₂.comp (f := systemInProof_4) (QExpansionSystems.computableInProof.comp computableGtBound) hg hN,
      fun _ => rfl⟩
  obtain ⟨D, hD, eD⟩ : ∃ D : α × ℕ → ℕ, Computable D ∧ ∀ x j, boundInProof_2 (e j) (g x) (N x) (r x) = D (x, j) :=
    ⟨_, computableGtBound_4 (hg.comp .fst) (hN.comp .fst) he .snd (hr.comp .fst), fun _ _ => rfl⟩
  obtain ⟨T, hT, eT⟩ : ∃ T : α × ℕ → ℕ, Computable T ∧ ∀ x j, bound (e j) (denseInProof_8 (g x) (N x) (r x)) = T (x, j) :=
    ⟨_, (computableGtBound_5 he).comp .snd ((computableGt_90 hg hN hr).comp .fst), fun _ _ => rfl⟩
  obtain ⟨m, hm, em⟩ : ∃ m, Computable m ∧ ∀ x,
      negOneSmul (g x) (N x) ((List.range (d x + 1)).map fun j => D (x, j)).sum = m x :=
    ⟨_, computableGt_84 hg hN (computableGtSum (map (computableGtRange (add hd (.const 1))) hD)), fun _ => rfl⟩
  obtain ⟨S, hS, eSImpl⟩ : ∃ S : α × ℕ → ℕ, Computable S ∧ ∀ x j,
      ((List.range (T (x, j) + 1)).map (C j)).sum = S (x, j) :=
    ⟨_, computableGtSum (map (h := fun x n => C x.2 n) (computableGtRange (add hT (.const 1)))
      (hC.comp (Computable.snd.comp .fst) .snd)), fun _ _ => rfl⟩
  simp only [rangeBound_4, erImpl, polynomialEqMvPolynomial, eD, eT, em, eSImpl]
  fun_prop

theorem computableGt_93 (he : Computable₂ e) (hC : Computable₂ C) (hd : Computable d) :
    Computable fun x => factorialInProof_147 e C (g x) (N x) (d x) := by
  have level := computableGt_283 hg hN hd
  unfold factorialInProof_147
  exact add (computableGt_26 hg hN he hC level) level

end ExplicitAbelianVarieties
