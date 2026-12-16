import P.DiophantineApplications.DirectionalValuations.PrimrecSuccEqZero

namespace Arithmetic.LevelSeven
open Arithmetic.FourTermSeventhPowers Classical

theorem finiteLevelSeven : PlaceMaxCondition_8 := by
  rintro ⟨hL, -, hO, hP, -, -, -, -, -, hE⟩ hM K F _ _ _ _ _ D u s - B hB C ⟨-, ty⟩ ⟨x0, h0⟩ k hk hd
  have := C.finite
  have sub : ∀ δ q, algebraMapIff D δ u ⊆ univImageUniv D δ q u := fun δ q => (hE K F D u s 1 1 δ q).2.1
  have bs : ∀ x, ∃ t, FieldCharZeroCharZeroQuotData (C.S x) t := fun x => have ⟨t, h, _⟩ := C.levelSeven x; ⟨t, h⟩
  have hq : ∀ x, ∃ q, BoundMaxOfFnData (C.S x).finsuppStrictBound (C.S x).δ0 q := fun x =>
    have ⟨t, h⟩ := bs x; hL.1.1 K F D u s _ _ t (smallDualNumberLt _).1 (C.S x).subgroupEquivIdentity h.1
  choose q0 hq using hq
  have low := fun x => (subIffLeExp hL hE s _ (bs x) (hq x) (C.frob x) (ty x) (C.differentiableOnGtFderiv s hB x).some).1
  have out := C.cardBound (fun x => ¬ NonnegativeMaxNonnegativeCondition D (C.S x).finsuppStrictBound u) (fun e e' he h ⟨i, hi⟩ => by
    obtain ⟨-, -, l, -, t⟩ := C.edge e e' he
    have z : NonnegativeMaxNonnegativeCondition D ((C.S e.1).w e.2) u :=
      ⟨i, (nonnegativeIff s.ne (fun g hg => (t g (sub _ _ hg)).2.2) _).2 (nonnegativeStrictBound_2 s.ne _ e'.2 _ hi)⟩
    by_cases o : ArithmeticLevelSevenCondition (C.S e.1).finsuppStrictBound u
    · exact (hP K F D u s _ _ _ (bs _) (hq _) (C.frob _) (low _) h o).2 (ty _).1 _ z
    · exact ((hO K F D u s _ _ _ (bs _) (hq _) (C.frob _) (low _) h o).2 (ty _).1).1 _ z) h0
  obtain ⟨x, m, least⟩ := Set.exists_min_image {x | MatrixAlgCondition u (C.S x)} C.height (Set.toFinite _) (C.atTopAlgebraMap s hB)
  obtain ⟨n, j0Impl, hn, mv⟩ := id m
  set S := C.S x
  have pos : ∀ (w : Valuation F Γ) {a : F}, a ≠ 0 → 0 < w a := fun w _ h => zero_lt_iff.2 (by simpa)
  have no : ¬ ArithmeticLevelSevenCondition S.finsuppStrictBound u := fun o => mv (-1) <| by
    rw [show u j0Impl / u n - algebraMap K F (-1) = (u j0Impl + u n) / u n by simp; field_simp [s.ne n], map_div₀,
      div_lt_one₀ (pos _ (s.ne n)), hn]
    exact o _ _
  have eq := ((hO K F D u s _ _ _ (bs x) (hq x) (C.frob x) (low x) (out x) no).2 (ty x).1).2 m
  obtain ⟨d0⟩ := C.differentiableOnGtFderiv s hB x
  set b := u 0 + u 3
  have b0Impl : b ≠ 0 := s.off 0 3 (by decide)
  have evalIdentity : ∀ i j, i ≠ j → S.finsuppStrictBound (u i + u j) = S.finsuppStrictBound b := fun i j h =>
    le_antisymm (DualNumberInProof.notLtAbsurdLe S d0 (eq d0 i j 0 3 h (by decide)).le) (DualNumberInProof.notLtAbsurdLe S d0 (eq d0 i j 0 3 h (by decide)).ge)
  have symDistinct : ∀ i, S.finsuppStrictBound (u i + u i) < S.finsuppStrictBound (u n) := fun i => by
    rw [← two_mul, map_mul]
    exact (mul_lt_of_lt_one_left (pos _ (s.ne i)) (smallDualNumberLt S).1).trans_le (maxIdentity_3.1 hn i)
  have nb : S.finsuppStrictBound (u n) = S.finsuppStrictBound b := by
    refine le_antisymm ?_ (S.finsuppStrictBound.map_add_le (maxIdentity_3.1 hn 0) (maxIdentity_3.1 hn 3))
    by_contra c
    refine no fun i j => hn ▸ ?_
    rcases eq_or_ne i j with rfl | h
    exacts [symDistinct i, evalIdentity i j h ▸ not_le.1 c]
  have valuationLtOne_10 : ∀ a, S.finsuppStrictBound (a / b) < 1 ↔ S.finsuppStrictBound a < S.finsuppStrictBound b := fun a => by rw [map_div₀, div_lt_one₀ (pos _ b0Impl)]
  have le1Impl : ∀ i, S.finsuppStrictBound (u i / b) ≤ 1 := fun i => by
    rw [map_div₀, div_le_one₀ (pos _ b0Impl), ← nb]; exact maxIdentity_3.1 hn i
  have hc : ∀ i, ∃ c : K, S.finsuppStrictBound ((u i + u 3) / b - algebraMap K F c) < 1 := fun i => by
    rcases eq_or_ne i 3 with rfl | h
    · exact ⟨0, by rw [map_zero, sub_zero, valuationLtOne_10, ← nb]; exact symDistinct 3⟩
    · exact S.regular _ fun d => by rw [map_div₀, eq d i 3 0 3 h (by decide), div_self (pos _ b0Impl).ne']
  choose c hc using hc
  have hc' : ∀ i, S.finsuppStrictBound (u 3 / b - algebraMap K F (c i) - -(u i / b)) < 1 := fun i => by
    convert hc i using 2; ring
  have notBallCountable : ∀ a : K, ¬ S.finsuppStrictBound (u 3 / b - algebraMap K F a) < 1 := fun a ha => by
    have v : ∀ i, S.finsuppStrictBound (u i / b - algebraMap K F (c i - a)) < 1 := fun i => by
      convert S.finsuppStrictBound.map_sub_lt (hc' i) ha using 2; rw [map_sub]; ring
    have un : S.finsuppStrictBound (u n / b) = 1 := by rw [map_div₀, nb, div_self (pos _ b0Impl).ne']
    have cn : S.finsuppStrictBound (algebraMap K F (c n - a)) = 1 := by
      rw [← un]; exact S.finsuppStrictBound.map_eq_of_sub_lt (by rw [un, Valuation.map_sub_swap]; exact v n)
    have c0 : algebraMap K F (c n - a) ≠ 0 := fun z => by simp [z] at cn
    refine mv ((c j0Impl - a) / (c n - a)) ?_
    have e : u j0Impl / u n - algebraMap K F ((c j0Impl - a) / (c n - a)) = ((u j0Impl / b - algebraMap K F (c j0Impl - a)) * (u n / b) -
        (u n / b - algebraMap K F (c n - a)) * (u j0Impl / b)) / (u n / b * algebraMap K F (c n - a)) := by
      rw [map_div₀]; field_simp [s.ne n]; ring
    rw [e, map_div₀, map_mul, un, cn, mul_one, div_one]
    refine S.finsuppStrictBound.map_sub_lt ?_ ?_ <;> rw [map_mul] <;> exact (mul_le_of_le_one_right' (le1Impl _)).trans_lt (v _)
  have c1 : ∀ i, S.finsuppStrictBound (algebraMap K F (c i)) ≤ 1 := fun i => by
    have := S.finsuppStrictBound.map_sub_le (S.finsuppStrictBound.map_add_le (le1Impl i) (le1Impl 3)) (hc i).le
    rwa [← add_div, sub_sub_cancel] at this
  have key := hM K F D u s S (C.evalInProof_2 x) (u 3 / b) 4 c k 1 (C.levelSeven x)
    (le_antisymm (le1Impl 3) (by simpa using notBallCountable 0)) notBallCountable hk.1 odd_one (fun i => ⟨c1 i, fun j h => ?_⟩) (by norm_num)
    (fun d hd' => ⟨fun _ => by simp, fun i hi => ?_⟩)
  · have := hk.2.1; norm_num at key this; linarith
  · have one : S.finsuppStrictBound ((u i + u j) / b) = 1 := by rw [map_div₀, evalIdentity i j h, div_self (pos _ b0Impl).ne']
    rw [← one]
    refine S.finsuppStrictBound.map_eq_of_sub_lt ?_
    rw [one]
    convert S.finsuppStrictBound.map_sub_lt (S.finsuppStrictBound.map_sub_lt (hc j) (hc i)) ((valuationLtOne_10 _).2 (nb ▸ symDistinct j)) using 2
    simp; ring
  · have one : S.finsuppStrictBound (u 3 / b - algebraMap K F (c i)) = 1 :=
      le_antisymm (S.finsuppStrictBound.map_sub_le (le1Impl 3) (c1 i)) (not_lt.1 (notBallCountable _))
    have e1 : S.w d (u i / b) = S.w d (u 3 / b - algebraMap K F (c i)) := by
      rw [← Valuation.map_neg]
      exact (S.w d).map_eq_of_sub_lt (DualNumberInProof.eqOrNeZeroLtIffLt S d (by rw [one, Valuation.map_sub_swap]; exact hc' i))
    have smImpl : S.w d (u i) < S.w d b := by
      rw [← div_lt_one₀ (pos _ b0Impl), ← map_div₀, primrecSuccIff (pos _ (div_ne_zero (s.ne i) b0Impl)).ne' one_ne_zero, e1, S.size, one,
        normRightCongrRight]
      exact .inr ⟨rfl, hi⟩
    have addBoundMinpolyIdentity : ∀ j, j ≠ i → S.w d (u j) = S.w d b := fun j h => by
      rw [← eq d j i 0 3 h (by decide)] at smImpl ⊢
      exact (S.w d).map_eq_of_sub_lt (by simpa using smImpl)
    obtain ⟨j, hj⟩ := exists_ne i
    rw [← e1, map_div₀, ← addBoundMinpolyIdentity j hj, ← map_div₀]
    have m := fun δ a => univImageInclusion (M := 200) (by norm_num) (mMemUnivImage one_pos (levelSevenMembership D δ u a))
    refine C.mulIdentity_10 (u i / u j) (fun δ q => sub δ q (getMemUnivImage (by norm_num) (levelSevenMembership D δ u i) (levelSevenMembership D δ u j)
      (s.ne j))) _ (fun e => (C.S e.1).w e.2 (u j) = maxCoordinateValuation ((C.S e.1).w e.2) u ∧ C.height e.1 ≤ C.height x)
      (fun e e' he lt p a => ?_) (fun e p => (C.kinds e.1 e.2).imp_right ?_) x d hd' ⟨maxIdentity_3.2 fun a => ?_, le_rfl⟩
    · obtain ⟨-, -, l, -, t⟩ := C.edge e e' he
      exact ⟨maxIdentityAlgebraMapEq s.ne _ (fun mm => absurd (least _ mm) (not_le.2 (lt.trans_le p.2))) (maxIdentity_3.2 fun r => DualNumberInProof.notLtAbsurdLe _ e'.2
        ((iffEqOrNeInvNeZero (fun g hg => (t g (sub _ _ hg)).2.2) (m _ r) (m _ j)).1 (maxIdentity_3.1 p.1 r))) a, lt.le.trans p.2⟩
    · rw [primrecSuccIdentity_5 (s.ne i) (s.ne j)]
      rintro (h | h)
      · simp [primrecSuccEqZero_2 h (hB (.inl ⟨i, rfl⟩)), primrecSuccEqZero_2 h (hB (.inl ⟨j, rfl⟩))]
      · rw [p.1]; exact hd e.1 e.2 h i
    · rcases eq_or_ne a i with rfl | h
      exacts [(smImpl.trans_eq (addBoundMinpolyIdentity j hj).symm).le, ((addBoundMinpolyIdentity a h).trans (addBoundMinpolyIdentity j hj).symm).le]

end Arithmetic.LevelSeven
