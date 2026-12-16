import P.DiophantineApplications.DirectionalValuations.MulIdentity

namespace Arithmetic.LevelSeven
open Arithmetic.FourTermSeventhPowers Classical

variable {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}

theorem univImageInclusion {N M : ℕ} (h : N ≤ M) {L : List F} {g : F} : g ∈ univImage N L → g ∈ univImage M L :=
  fun ⟨e, he, hg⟩ => ⟨e, fun i => (he i).trans (by exact_mod_cast h), hg⟩
theorem univImageMembership_2 {N : ℕ} {L : List F} {g : F} : g ∈ univImage N L → g⁻¹ ∈ univImage N L := by
  rintro ⟨e, he, rfl⟩
  exact ⟨-e, fun i => by simpa using he i, by simp [Finset.prod_inv_distrib]⟩
theorem powMemUnivImage {N : ℕ} {L : List F} {g : F} (n : ℕ) : g ∈ univImage N L → g ^ n ∈ univImage (N * n) L := by
  rintro ⟨e, he, rfl⟩
  refine ⟨fun i => e i * n, fun i => ?_, by simp only [← Finset.prod_pow, zpow_mul, zpow_natCast]⟩
  rw [abs_mul, Nat.abs_cast]; push_cast; gcongr; exact he i
theorem mulMemUnivImage {N M : ℕ} {L : List F} {g h : F} (g0Impl : g ≠ 0) :
    g ∈ univImage N L → h ∈ univImage M L → g * h ∈ univImage (N + M) L := by
  rintro ⟨e, he, rfl⟩ ⟨f, hf, rfl⟩
  refine ⟨e + f, fun i => (abs_add_le _ _).trans (by push_cast; exact add_le_add (he i) (hf i)), ?_⟩
  rw [← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun i _ => ?_
  rcases eq_or_ne (L.get i) 0 with z | n
  · have : e i = 0 := by
      by_contra c; exact Finset.prod_ne_zero_iff.1 g0Impl i (Finset.mem_univ i) (by rw [z, zero_zpow _ c])
    simp [this]
  · exact (zpow_add₀ n _ _).symm

theorem subringIdentityMembership (δ : F → F) (u : Fin 4 → F) (i j : Fin 4) : subringIdentity D (u i / u j) ∈ rangeEqTop D δ u := by
  unfold rangeEqTop
  exact List.mem_append_left _ (List.mem_append_right _ (List.mem_flatMap.2 ⟨i, List.mem_finRange i,
    List.mem_append_left _ (List.mem_append_right _ (List.mem_ofFn.2 ⟨j, rfl⟩))⟩))

noncomputable def analyticAtIdentity (D : Derivation K F F) (u : Fin 4 → F) (i j n : Fin 4) : F :=
  (u n)⁻¹ ^ 2 * (u i * (u j * subringIdentity D (u i / u j) ^ 7))
theorem unfoldMapPowEq {w : Valuation F Γ} {u : Fin 4 → F} {n : Fin 4} (h : w (u n) = maxCoordinateValuation w u) (i j : Fin 4) :
    pp D w u i j = w (analyticAtIdentity D u i j n) := by
  unfold pp analyticAtIdentity
  rw [← h, ← map_pow, ← map_div₀]; congr 1; ring
theorem aMemSubring (δ : F → F) {u : Fin 4 → F} (hu : ∀ i, u i ≠ 0) (i j n : Fin 4) :
    analyticAtIdentity D u i j n ∈ univImage 11 (rangeEqTop D δ u) :=
  have m := fun i => mMemUnivImage one_pos (levelSevenMembership D δ u i)
  mulMemUnivImage (N := 1 * 2) (M := 1 + (1 + 1 * 7)) (by simp [hu]) (powMemUnivImage 2 (univImageMembership_2 (m n)))
    (mulMemUnivImage (hu i) (m i) (mulMemUnivImage (hu j) (m j) (powMemUnivImage 7 (mMemUnivImage one_pos (subringIdentityMembership δ u i j)))))
theorem leSupMemUnivLe_3 (w : Valuation F Γ) (u : Fin 4 → F) (i j : Fin 4) : pp D w u i j ≤ maxWronskianRatio D w u :=
  Finset.le_sup (f := fun c : Fin 4 × Fin 4 => pp D w u c.1 c.2) (Finset.mem_univ (i, j))
theorem existsExistsMemEqSupUniv_3 {u : Fin 4 → F} (s : SubMatrixRelEqCases D u) (w : Valuation F Γ) : ∃ i j n, w (u n) = maxCoordinateValuation w u ∧
    maxWronskianRatio D w u = w (analyticAtIdentity D u i j n) ∧ analyticAtIdentity D u i j n ≠ 0 := by
  obtain ⟨n, hn⟩ := existsExistsMemEqSupUniv_2 w u
  obtain ⟨c, -, hc⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty
    fun c : Fin 4 × Fin 4 => pp D w u c.1 c.2
  have e : maxWronskianRatio D w u = w (analyticAtIdentity D u c.1 c.2 n) := hc.trans (unfoldMapPowEq hn _ _)
  refine ⟨_, _, n, hn, e, fun z => ?_⟩
  obtain ⟨i, j, h⟩ := s.atTopAlgebraMap
  have := leSupMemUnivLe_3 (D := D) w u i j
  rw [e, z, unfoldMapPowEq hn] at this
  simp [analyticAtIdentity, subringIdentity, s.ne, h] at this
theorem leAntisymmSupLeEq_7 {u : Fin 4 → F} {w : Valuation F Γ} {i j n} (hn : w (u n) = maxCoordinateValuation w u)
    (h : ∀ k l, w (analyticAtIdentity D u k l n) ≤ w (analyticAtIdentity D u i j n)) : maxWronskianRatio D w u = w (analyticAtIdentity D u i j n) :=
  le_antisymm (Finset.sup_le fun c _ => (unfoldMapPowEq hn c.1 c.2).trans_le (h _ _)) ((unfoldMapPowEq hn i j).symm.trans_le (leSupMemUnivLe_3 w u i j))

theorem primrecSuccNonneg_8 {u : Fin 4 → F} (hu : ∀ i, u i ≠ 0) {v : Valuation F Γ} {i j n} (hn : primrecSucc (v (u n)) = primrecSucc (maxCoordinateValuation v u))
    (h1 : ∀ g, D g ≠ 0 → (0 ≤ primrecSucc (v g) → 0 ≤ primrecSucc (v (D g))) ∧ -1 ≤ primrecSucc (v (D g)) - primrecSucc (v g))
    (f : ∀ i, valuationIdentity v u i = 0 ∨ 7 ≤ valuationIdentity v u i) (n0 : analyticAtIdentity D u i j n ≠ 0) : 0 ≤ primrecSucc (v (analyticAtIdentity D u i j n)) := by
  have starIdentitySubEqAddNeg : subringIdentity D (u i / u j) ≠ 0 := fun z => n0 (by simp [analyticAtIdentity, z])
  have d0 : D (u i / u j) ≠ 0 := fun z => starIdentitySubEqAddNeg (by simp [subringIdentity, z])
  have tendstoGtAtTop := div_ne_zero (hu i) (hu j)
  have M : ∀ a b : F, a ≠ 0 → b ≠ 0 → primrecSucc (v (a * b)) = primrecSucc (v a) + primrecSucc (v b) := fun a b ha hb => by
    rw [map_mul, primrecSuccIdentity (by simpa) (by simpa)]
  have P : ∀ (a : F) (k : ℕ), a ≠ 0 → primrecSucc (v (a ^ k)) = k * primrecSucc (v a) := fun a k ha => by
    rw [map_pow, primrecSuccIdentity_2 (by simpa)]
  have a1 := M _ _ tendstoGtAtTop (hu j)
  have a2 := M _ _ starIdentitySubEqAddNeg tendstoGtAtTop
  have a3 := M _ _ (inv_ne_zero (hu n)) (hu n)
  rw [div_mul_cancel₀ _ (hu j)] at a1
  rw [show subringIdentity D (u i / u j) * (u i / u j) = D (u i / u j) from div_mul_cancel₀ _ tendstoGtAtTop] at a2
  rw [inv_mul_cancel₀ (hu n), map_one, normRightCongrRight] at a3
  have := h1 _ d0; have singleMembership := f i; have fj := f j
  unfold valuationIdentity at singleMembership fj
  rw [analyticAtIdentity, M _ _ (by simp [hu]) (by simp [hu, starIdentitySubEqAddNeg]), M _ _ (hu i) (by simp [hu, starIdentitySubEqAddNeg]), M _ _ (hu j) (by simp [starIdentitySubEqAddNeg]),
    P _ _ (inv_ne_zero (hu n)), P _ _ starIdentitySubEqAddNeg]
  push_cast; omega

theorem contInProof : ArithmeticCondition_159 := by
  rintro ⟨⟨⟨hF, -⟩, -⟩, -, -, -, -, -, -, -, -, hE⟩ ho K F _ _ _ _ _ D u s f B hB C I hI ⟨-, ty⟩
  by_contra no
  have sub : ∀ δ q, algebraMapIff D δ u ⊆ univImageUniv D δ q u := fun δ q => (hE K F D u s 1 1 δ q).2.1
  have cont : ∀ x d, maxWronskianRatio D ((C.S x).w d) u ≠ 0 ∧ logLeNatAbs (maxWronskianRatio D ((C.S x).w d) u) = logLeNatAbs (maxWronskianRatio D (C.S x).finsuppStrictBound u) := fun x d => by
    obtain ⟨i, j, n, hn, e, n0⟩ := existsExistsMemEqSupUniv_3 s ((C.S x).w d)
    rw [e, leAntisymmSupLeEq_7 (maxIdentity_3.2 fun k => DualNumberInProof.notLtAbsurdLe _ d (maxIdentity_3.1 hn k)) fun k l =>
      DualNumberInProof.notLtAbsurdLe _ d ((unfoldMapPowEq hn k l).symm.trans_le ((leSupMemUnivLe_3 _ u k l).trans e.le))]
    exact ⟨by simpa using n0, (C.S x).size _ _⟩
  have stop : ∀ x, (∀ d, 0 ≤ primrecSucc (maxWronskianRatio D ((C.S x).w d) u)) → ¬ MatrixAlgCondition u (C.S x) := fun x h m => by
    obtain ⟨t, b, -⟩ := C.levelSeven x
    obtain ⟨q, hq⟩ := hF K F D u s _ _ t (by simpa using (C.S x).small) (C.S x).subgroupEquivIdentity b.1
    obtain ⟨i, j, n, -, e, n0⟩ := existsExistsMemEqSupUniv_3 s (C.S x).finsuppStrictBound
    obtain ⟨σ, z⟩ := ho K F D u s _ q _ ⟨t, b⟩ hq (C.frob x) I hI (ty x) m fun d =>
      (multiplicativeIff (cont x d).1 (by rw [e]; simpa using n0)).2 (.inr ⟨(cont x d).2, by rw [e, (C.S x).hPrimrecSuccEqZero]; exact h d⟩)
    exact no ⟨σ, x, m, z⟩
  obtain ⟨x, m⟩ := C.atTopAlgebraMap s hB
  obtain ⟨d0⟩ := C.differentiableOnGtFderiv s hB x
  obtain ⟨Y, -, hRatFuncIdentity, hY⟩ := C.max (fun e => maxWronskianRatio D ((C.S e.1).w e.2) u) (fun _ => True) (fun _ _ _ _ => trivial)
    (fun x d _ _ => ⟨fun d' => ⟨(cont x d').1, (cont x d').2.trans (cont x d).2.symm⟩, fun h d' => by
      obtain ⟨i, j, n, hn, e, n0⟩ := existsExistsMemEqSupUniv_3 s (C.S x).finsuppStrictBound
      have le : ∀ a, primrecSucc (maxWronskianRatio D ((C.S x).w a) u) ≤ primrecSucc ((C.S x).w a (analyticAtIdentity D u i j n)) := fun a => by
        have := (unfoldMapPowEq (maxIdentityAlgebraMapEq s.ne _ (stop x h) hn a) i j).symm.trans_le (leSupMemUnivLe_3 (D := D) _ u i j)
        rw [multiplicativeIff (by simpa using n0) (cont x a).1, (cont x a).2, e, (C.S x).size] at this
        exact (this.resolve_left (lt_irrefl _)).2
      exact le_antisymm (valueEqZero_106 ((C.S x).fin _) (fun a => (h a).trans (le a)) ((C.S x).sum _).le d' ▸ le d')
        (h d')⟩)
    (fun e e' he _ => by
      obtain ⟨i, j, n, hn, h, n0⟩ := existsExistsMemEqSupUniv_3 s ((C.S e.1).w e.2)
      obtain ⟨-, -, l, -, t⟩ := C.edge e e' he
      have tr : ∀ a b : F, b ≠ 0 → b⁻¹ * a ∈ algebraMapIff D ((C.S e.1).δ e.2) u → (C.S e.1).w e.2 a ≤ (C.S e.1).w e.2 b →
          (C.S e'.1).w e'.2 a ≤ (C.S e'.1).w e'.2 b := fun a b b0Impl hm => by
        have := (t _ (sub _ _ hm)).2.2
        rw [← div_eq_inv_mul, map_div₀, map_div₀, div_le_one₀ (zero_lt_iff.2 (by simpa)),
          div_le_one₀ (zero_lt_iff.2 (by simpa))] at this
        exact this.1
      have h' := leAntisymmSupLeEq_7 (maxIdentity_3.2 fun k => tr _ _ (s.ne n) (div_eq_inv_mul (u k) (u n) ▸ getMemUnivImage (by norm_num)
        (levelSevenMembership D _ u k) (levelSevenMembership D _ u n) (s.ne n)) (maxIdentity_3.1 hn k)) fun k l => tr _ _ n0
          (univImageInclusion (by norm_num) (mulMemUnivImage (inv_ne_zero n0) (univImageMembership_2 (aMemSubring _ s.ne i j n)) (aMemSubring _ s.ne k l n)))
          ((unfoldMapPowEq hn k l).symm.trans_le ((leSupMemUnivLe_3 _ u k l).trans h.le))
      rw [h, h']
      exact C.subLtOne_2 he (sub _ _ (univImageInclusion (by norm_num) (aMemSubring _ s.ne i j n))) (by simpa using n0))
    (fun e => (C.kinds e.1 e.2).imp_right <| by
      obtain ⟨i, j, n, hn, h, n0⟩ := existsExistsMemEqSupUniv_3 s ((C.S e.1).w e.2)
      rw [h]
      rintro (⟨R, h1, h2⟩ | ⟨v, idealSpan, normedFieldEqNorm, h1, -, h3⟩)
      · have r := fun i => h1 _ (hB (.inl ⟨i, rfl⟩))
        have q : ∀ i j, u i / u j ∈ R := fun i j => div_eq_mul_inv (u i) (u j) ▸ R.mul_mem (r i).1 (r j).2
        refine (h2 _ (R.mul_mem (R.pow_mem (r n).2 2) (R.mul_mem (r i).1 (R.mul_mem (r j).1 (R.pow_mem ?_ 7))))).2.2.2
        rw [subringIdentity, div_eq_mul_inv (D _), inv_div]
        exact R.mul_mem (h2 _ (q i j)).1 (q j i)
      · have := valuationIdentityEqToFinset s.ne (fun g hg => h3 g (sub _ _ hg)) n
        rw [(h3 _ (sub _ _ (univImageInclusion (by norm_num) (aMemSubring _ s.ne i j n)))).1]
        refine primrecSuccNonneg_8 s.ne ?_ h1 (f v idealSpan normedFieldEqNorm) n0
        unfold valuationIdentity at this
        rw [hn] at this; omega)
    (e0 := ⟨x, d0⟩) (cont _ _).1 trivial
  exact stop x (fun d => ((congrArg primrecSucc (hY ⟨x, d⟩)).trans hRatFuncIdentity).ge) m

end Arithmetic.LevelSeven
