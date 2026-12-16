import P.EffectiveAbelianVarieties.ProjectiveThetaEmbeddings.ToOverIsMonHom
import P.EffectiveAbelianVarieties.ProjectiveThetaEmbeddings.MemEquivFin
import P.EffectiveAbelianVarieties.ProjectiveThetaEmbeddings.OptionEquivLeftEqAeval
set_option autoImplicit false

open CategoryTheory AlgebraicGeometry Matrix CanonicalHeights.P.AddGroupBasicOpenTheory in
open ThetaConstants.repEqZero (EncArrTopEncData cjImpl) in
theorem CanonicalHeights.P.canonicalHeights_15 (isTranscendenceBasisEqTrdeg : CanonicalHeights.ElimInrInjectiveCondition) (canonicalHeights_5 : CanonicalHeights.AddSubgroupMatrixCondition_4) : CanonicalHeights.ElimInrEmbeddingCondition := by
  intro K _ A m c e
  obtain ⟨y, hy⟩ := (isTranscendenceBasisEqTrdeg K A m c).1
  obtain ⟨Ω₀, j₀, t₀⟩ := ThetaConstants.repEqZero.existsIsAlgebraic_3 (g := A.dim) (avImpl A) e rfl
  obtain ⟨U, t, u, N₀, x, -⟩ := t₀.exp
  let mem : EncArrTopEncData (avImpl A) e → Fin m → Prop := fun P j => ⊤ ≤ P.xIdentity_2 ⁻¹ᵁ c.U j
  let val : EncArrTopEncData (avImpl A) e → Fin m → Fin m → ℂ := fun P j i => AllData.ev P.xIdentity_2 (c.U j) (c.s j i)
  have h0 : ∀ P, ∃ j, mem P j := fun P => evalEqFderiv P.xIdentity_2 c.U c.cover
  have h1 : ∀ P j, mem P j → val P j j = 1 := fun P j p => (congrArg (AllData.ev P.xIdentity_2 (c.U j)) (c.self j)).trans (aevalEqOptionEquivLeft P.xIdentity_2 _ p)
  have h2 : ∀ P j i, mem P j → val P j i ≠ 0 → mem P i := fun P j i p n => optionEquivLeftEqAeval_2 P.xIdentity_2 p (c.s j i) n (c.inf i j)
  have h3 : ∀ P i j k, mem P i → mem P j → val P j k = val P j i * val P i k := fun P i j k p q =>
    c.mul ℂ (e.comp (algebraMap K Q)) P i j k p q
  have h4 : ∀ P P' j, mem P j → mem P' j → (∀ i, val P j i = val P' j i) → P = P' := fun P P' j p q h =>
    c.inj ℂ (e.comp (algebraMap K Q)) P P' j p q h
  obtain ⟨Ω, N, n, j, Λ, H, ϑ, sg, dt, n0, hj, k1Impl, k2Impl, hΛ, lt, pr, aevalMemSubmodule_2, t1, t2, t3Impl, univPiFinset⟩ :=
    tor canonicalHeights_5 u (AllData.allData K (avImpl A) U t _ u x) mem val h0 h1 h2 h3 h4 fun j i => x.differentiableAtGtTop (c.U j) (c.s j i)
  let ι : MatrixMvPolynomialMatrixZeroLocus A →+ EncArrTopEncData (avImpl A) e := AllData.Pt.map (avImpl A) e rfl
  obtain ⟨G, hG⟩ := existsAddSubgroup u N ι
  refine ⟨y, Ω, j, Λ, G, hy, ⟨rfl, sg, ⟨k1Impl, n, n0, k2Impl⟩, U, t, u, N, x, dt, hj⟩, ⟨fun a => ?_, fun a P => ?_⟩,
    ⟨lt, pr, fun a => ?_, ⟨fun z => ?_, fun a h => ?_⟩, fun z n n0 h => ?_⟩, H, ϑ, aevalMemSubmodule_2, t1, t2, fun z P h => ?_, t3Impl, fun z κ η h => ?_⟩
  · rw [hΛ, hj]
  · rw [hG, hj]
  · obtain ⟨w, hw⟩ := x.surj (ι a)
    obtain ⟨z, rfl⟩ := surjectiveMulVec dt w
    exact ⟨z, (hG z a).2 hw⟩
  · rw [hG, hΛ, map_zero]
  · rw [hG, mulVec_zero, map_zero] at h
    exact AllData.injectiveInProof_3 (avImpl A) e rfl (h.symm.trans (map_zero ι).symm)
  · obtain ⟨P, hP⟩ := algebraMapIdentity_4 (u (N *ᵥ z)) fun σ k => ThetaConstants.repEqZero.qIdentity_6 k (isOfFinAddOrderInProof u N n0 ((hΛ _).1 h))
    exact ⟨P, (hG z P).2 hP.symm⟩
  · obtain ⟨i, p, q⟩ := hy P
    obtain ⟨p1, p2⟩ := evalEqMatrix (avImpl A) e rfl P (U := c.U i) p
    have h5 := univPiFinset z i
    rw [(hG z P).1 h] at h5
    obtain ⟨κ, -, r⟩ := h5 p1
    refine ⟨κ, r.trans (congrArg (κ • ·) (funext fun l => ?_))⟩
    exact (p2 (c.s i l)).trans (congrArg e (congrFun q l).symm)
  · obtain ⟨i, p⟩ := h0 (u (N *ᵥ z))
    obtain ⟨a, ha, r⟩ := univPiFinset z i p
    obtain ⟨P, hP⟩ := algebraMapIdentity_4 (u (N *ᵥ z)) fun σ k => by
      have q : mem (cjImpl (avImpl A) (fun z _ => k z) (u (N *ᵥ z))) i ∧ ∀ s, AllData.ev (cjImpl (avImpl A) (fun z _ => k z) (u (N *ᵥ z))).xIdentity_2 (c.U i) s =
          (σ : ℂ →+* ℂ) (AllData.ev (u (N *ᵥ z)).xIdentity_2 (c.U i) s) := evalEqMatrix (avImpl A) (σ : ℂ →+* ℂ) _ (u (N *ᵥ z)) (U := c.U i) p
      exact h4 _ _ i q.1 p fun l => (q.2 (c.s i l)).trans (aevalEqU e (σ : ℂ →+* ℂ) k ha (h1 _ i p) (r.symm.trans h) l)
    exact ⟨P, (hG z P).2 hP.symm⟩
