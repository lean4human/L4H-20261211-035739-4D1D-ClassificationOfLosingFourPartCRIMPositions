import Target

namespace CrimBridge


/-- The positive rows of a nonincreasing quadruple. -/
private def p4 (a b c d : ℕ) : List ℕ :=
  [a, b, c, d].filter (fun x => x ≠ 0)

private theorem row_membership (a b c d : ℕ) (q : List ℕ)
    (hba : b ≤ a) (hcb : c ≤ b) (hdc : d ≤ c) :
    q ∈ (List.range (p4 a b c d).length).map (fun i => (p4 a b c d).eraseIdx i) ↔
      (0 < a ∧ q = p4 b c d 0) ∨ (0 < b ∧ q = p4 a c d 0) ∨
      (0 < c ∧ q = p4 a b d 0) ∨ (0 < d ∧ q = p4 a b c 0) := by
  by_cases ha : a = 0
  · have hb : b = 0 := by omega
    have hc : c = 0 := by omega
    have hd : d = 0 := by omega
    simp [ha, hb, hc, hd, p4]
  by_cases hb : b = 0
  · have hc : c = 0 := by omega
    have hd : d = 0 := by omega
    simp [ha, hb, hc, hd, p4, List.range_succ, Nat.pos_iff_ne_zero]
  by_cases hc : c = 0
  · have hd : d = 0 := by omega
    simp [ha, hb, hc, hd, p4, List.range_succ, Nat.pos_iff_ne_zero, or_comm]
  by_cases hd : d = 0
  · simp [ha, hb, hc, hd, p4, List.range_succ, Nat.pos_iff_ne_zero, or_comm]
  · simp [ha, hb, hc, hd, p4, List.range_succ, Nat.pos_iff_ne_zero, or_comm]

private theorem col_filter (l : List ℕ) (j : ℕ) :
    crimColDel (l.filter (fun x => x ≠ 0)) j = crimColDel l j := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    by_cases h : a = 0
    · subst a
      simpa [crimColDel, show (if j ≤ 0 then (0 : ℕ) - 1 else 0) = 0 by split <;> rfl]
        using ih
    · rw [List.filter_cons_of_pos (p := fun x => decide (x ≠ 0)) (decide_eq_true h)]
      simp only [crimColDel, List.map_cons, List.filter_cons]
      rw [show ((l.filter (fun x => x ≠ 0)).map (fun x => if j ≤ x then x - 1 else x)).filter
        (fun x => decide (x ≠ 0)) = (l.map (fun x => if j ≤ x then x - 1 else x)).filter
        (fun x => decide (x ≠ 0)) from ih]

private theorem width (a b c d : ℕ) (hba : b ≤ a) (hcb : c ≤ b) (hdc : d ≤ c) :
    (p4 a b c d).foldr max 0 = a := by
  have fold_filter (l : List ℕ) : (l.filter (fun x => x ≠ 0)).foldr max 0 = l.foldr max 0 := by
    induction l with
    | nil => rfl
    | cons x l ih =>
      by_cases hx : x = 0
      · rw [List.filter_cons_of_neg (p := fun y => decide (y ≠ 0)) (by simp [hx]), ih]
        simp [hx]
      · rw [List.filter_cons_of_pos (p := fun y => decide (y ≠ 0)) (decide_eq_true hx)]
        rw [List.foldr_cons, List.foldr_cons, ih]
  calc
    _ = [a, b, c, d].foldr max 0 := fold_filter _
    _ = a := by simp [max_eq_left hdc, max_eq_left hcb, max_eq_left hba]

private theorem col_membership (a b c d : ℕ) (q : List ℕ)
    (hba : b ≤ a) (hcb : c ≤ b) (hdc : d ≤ c) :
    q ∈ (List.range' 1 ((p4 a b c d).foldr max 0)).map (crimColDel (p4 a b c d)) ↔
      (b < a ∧ q = p4 (a - 1) b c d) ∨
      (c < b ∧ q = p4 (a - 1) (b - 1) c d) ∨
      (d < c ∧ q = p4 (a - 1) (b - 1) (c - 1) d) ∨
      (0 < d ∧ q = p4 (a - 1) (b - 1) (c - 1) (d - 1)) := by
  rw [width a b c d hba hcb hdc]
  simp only [List.mem_map, List.mem_range', Nat.one_mul]
  have col (j : ℕ) : crimColDel (p4 a b c d) j =
      p4 (if j ≤ a then a - 1 else a) (if j ≤ b then b - 1 else b)
        (if j ≤ c then c - 1 else c) (if j ≤ d then d - 1 else d) :=
    col_filter [a, b, c, d] j
  constructor
  · rintro ⟨j, ⟨hj, hja⟩, rfl⟩
    have hja' : j ≤ a := by omega
    rw [col]
    by_cases hjb : j ≤ b
    · by_cases hjc : j ≤ c
      · by_cases hjd : j ≤ d
        · exact Or.inr (Or.inr (Or.inr ⟨by omega, by simp [hja', hjb, hjc, hjd]⟩))
        · exact Or.inr (Or.inr (Or.inl ⟨by omega, by simp [hja', hjb, hjc, hjd]⟩))
      · exact Or.inr (Or.inl ⟨by omega, by simp [hja', hjb, hjc, show ¬ j ≤ d by omega]⟩)
    · exact Or.inl ⟨by omega, by simp [hja', hjb, show ¬ j ≤ c by omega, show ¬ j ≤ d by omega]⟩
  · rintro (⟨h, rfl⟩ | ⟨h, rfl⟩ | ⟨h, rfl⟩ | ⟨h, rfl⟩)
    · refine ⟨b + 1, ⟨b, by omega, by omega⟩, ?_⟩
      rw [col]
      simp [show b + 1 ≤ a by omega, show ¬ b + 1 ≤ c by omega, show ¬ b + 1 ≤ d by omega]
    · refine ⟨c + 1, ⟨c, by omega, by omega⟩, ?_⟩
      rw [col]
      simp [show c + 1 ≤ a by omega, show c + 1 ≤ b by omega, show ¬ c + 1 ≤ d by omega]
    · refine ⟨d + 1, ⟨d, by omega, by omega⟩, ?_⟩
      rw [col]
      simp [show d + 1 ≤ a by omega, show d + 1 ≤ b by omega, show d + 1 ≤ c by omega]
    · refine ⟨1, ⟨0, by omega, by omega⟩, ?_⟩
      rw [col]
      simp [show 1 ≤ a by omega, show 1 ≤ b by omega, show 1 ≤ c by omega, show 1 ≤ d by omega]

private def Next (a b c d e f g h : ℕ) : Prop :=
  (0 < a ∧ (e, f, g, h) = (b, c, d, 0)) ∨
  (0 < b ∧ (e, f, g, h) = (a, c, d, 0)) ∨
  (0 < c ∧ (e, f, g, h) = (a, b, d, 0)) ∨
  (0 < d ∧ (e, f, g, h) = (a, b, c, 0)) ∨
  (b < a ∧ (e, f, g, h) = (a - 1, b, c, d)) ∨
  (c < b ∧ (e, f, g, h) = (a - 1, b - 1, c, d)) ∨
  (d < c ∧ (e, f, g, h) = (a - 1, b - 1, c - 1, d)) ∨
  (0 < d ∧ (e, f, g, h) = (a - 1, b - 1, c - 1, d - 1))

private theorem followers (a b c d : ℕ) (q : List ℕ)
    (hba : b ≤ a) (hcb : c ≤ b) (hdc : d ≤ c) :
    q ∈ crimFollowers (p4 a b c d) ↔
      ∃ e f g h : ℕ, Next a b c d e f g h ∧ q = p4 e f g h := by
  simp only [crimFollowers, List.mem_append, row_membership _ _ _ _ _ hba hcb hdc,
    col_membership _ _ _ _ _ hba hcb hdc]
  constructor
  · rintro ((⟨ha, rfl⟩ | ⟨hb, rfl⟩ | ⟨hc, rfl⟩ | ⟨hd, rfl⟩) |
      (⟨ha, rfl⟩ | ⟨hb, rfl⟩ | ⟨hc, rfl⟩ | ⟨hd, rfl⟩))
    · exact ⟨b, c, d, 0, Or.inl ⟨ha, rfl⟩, rfl⟩
    · exact ⟨a, c, d, 0, Or.inr (Or.inl ⟨hb, rfl⟩), rfl⟩
    · exact ⟨a, b, d, 0, Or.inr (Or.inr (Or.inl ⟨hc, rfl⟩)), rfl⟩
    · exact ⟨a, b, c, 0, Or.inr (Or.inr (Or.inr (Or.inl ⟨hd, rfl⟩))), rfl⟩
    · exact ⟨a - 1, b, c, d, Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨ha, rfl⟩)))), rfl⟩
    · exact ⟨a - 1, b - 1, c, d, Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨hb, rfl⟩))))), rfl⟩
    · exact ⟨a - 1, b - 1, c - 1, d, Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨hc, rfl⟩)))))), rfl⟩
    · exact ⟨a - 1, b - 1, c - 1, d - 1, Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (⟨hd, rfl⟩))))))), rfl⟩
  · rintro ⟨e, f, g, h, hm, rfl⟩
    simp only [Next, Prod.mk.injEq] at hm
    rcases hm with hm | hm | hm | hm | hm | hm | hm | hm
    · obtain ⟨hlegal, rfl, rfl, rfl, rfl⟩ := hm
      exact Or.inl (Or.inl ⟨hlegal, rfl⟩)
    · obtain ⟨hlegal, rfl, rfl, rfl, rfl⟩ := hm
      exact Or.inl (Or.inr (Or.inl ⟨hlegal, rfl⟩))
    · obtain ⟨hlegal, rfl, rfl, rfl, rfl⟩ := hm
      exact Or.inl (Or.inr (Or.inr (Or.inl ⟨hlegal, rfl⟩)))
    · obtain ⟨hlegal, rfl, rfl, rfl, rfl⟩ := hm
      exact Or.inl (Or.inr (Or.inr (Or.inr (⟨hlegal, rfl⟩))))
    · obtain ⟨hlegal, rfl, rfl, rfl, rfl⟩ := hm
      exact Or.inr (Or.inl ⟨hlegal, rfl⟩)
    · obtain ⟨hlegal, rfl, rfl, rfl, rfl⟩ := hm
      exact Or.inr (Or.inr (Or.inl ⟨hlegal, rfl⟩))
    · obtain ⟨hlegal, rfl, rfl, rfl, rfl⟩ := hm
      exact Or.inr (Or.inr (Or.inr (Or.inl ⟨hlegal, rfl⟩)))
    · obtain ⟨hlegal, rfl, rfl, rfl, rfl⟩ := hm
      exact Or.inr (Or.inr (Or.inr (Or.inr (⟨hlegal, rfl⟩))))

private theorem next_bounds {a b c d e f g h : ℕ} (hba : b ≤ a) (hcb : c ≤ b)
    (hdc : d ≤ c) (hm : Next a b c d e f g h) :
    f ≤ e ∧ g ≤ f ∧ h ≤ g ∧ e + f + g + h < a + b + c + d := by
  simp only [Next, Prod.mk.injEq] at hm
  omega

private theorem sum_p4 (a b c d : ℕ) : (p4 a b c d).sum = a + b + c + d := by
  have sum_filter (l : List ℕ) : (l.filter (fun x => x ≠ 0)).sum = l.sum := by
    induction l with
    | nil => rfl
    | cons x l ih =>
      by_cases hx : x = 0
      · rw [List.filter_cons_of_neg (p := fun y => decide (y ≠ 0)) (by simp [hx]), ih]
        simp [hx]
      · rw [List.filter_cons_of_pos (p := fun y => decide (y ≠ 0)) (decide_eq_true hx)]
        rw [List.sum_cons, List.sum_cons, ih]
  unfold p4
  rw [sum_filter]
  simp [Nat.add_assoc]

private def Four (a b c d : ℕ) : Prop :=
  a % 2 = 0 ∧
    ((2 ≤ d ∧ ¬ (b % 2 = 1 ∧ c % 2 = 1)) ∨
    (d = 1 ∧ c = 1 ∧ (b = 1 ∨ b % 2 = 0)) ∨
    (d = 1 ∧ c = 2 ∧ (3 ≤ b ∨ a = 2)) ∨
    (d = 1 ∧ 3 ≤ c ∧ b % 2 = 1))

private def Candidate (a b c d : ℕ) : Prop :=
  a = 0 ∨
  (0 < b ∧ c = 0 ∧ a % 2 = 0) ∨
  (0 < c ∧ d = 0 ∧ 1 < a ∧ a % 2 = 1 ∧ b % 2 = 1 ∧ (1 < c ∨ b = 1)) ∨
  (0 < d ∧ Four a b c d)

private theorem no_candidate_move {a b c d e f g h : ℕ}
    (hba : b ≤ a) (hcb : c ≤ b) (hdc : d ≤ c) (hcand : Candidate a b c d)
    (hm : Next a b c d e f g h) : ¬ Candidate e f g h := by
  simp only [Next, Prod.mk.injEq] at hm
  rcases hm with hm | hm | hm | hm | hm | hm | hm | hm <;>
    obtain ⟨hlegal, rfl, rfl, rfl, rfl⟩ := hm <;>
    unfold Candidate Four at * <;> omega

private def HasCandidateMove (a b c d : ℕ) : Prop :=
  ∃ e f g h, Next a b c d e f g h ∧ Candidate e f g h

private theorem row₁ {a b c d : ℕ} (ha : 0 < a) (h : Candidate b c d 0) :
    HasCandidateMove a b c d :=
  ⟨b, c, d, 0, Or.inl ⟨ha, rfl⟩, h⟩

private theorem row₂ {a b c d : ℕ} (hb : 0 < b) (h : Candidate a c d 0) :
    HasCandidateMove a b c d :=
  ⟨a, c, d, 0, Or.inr (Or.inl ⟨hb, rfl⟩), h⟩

private theorem row₄ {a b c d : ℕ} (hd : 0 < d) (h : Candidate a b c 0) :
    HasCandidateMove a b c d :=
  ⟨a, b, c, 0, Or.inr (Or.inr (Or.inr (Or.inl ⟨hd, rfl⟩))), h⟩

private theorem col₁ {a b c d : ℕ} (hgap : b < a) (h : Candidate (a - 1) b c d) :
    HasCandidateMove a b c d :=
  ⟨a - 1, b, c, d, Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨hgap, rfl⟩)))), h⟩

private theorem col₂ {a b c d : ℕ} (hgap : c < b) (h : Candidate (a - 1) (b - 1) c d) :
    HasCandidateMove a b c d :=
  ⟨a - 1, b - 1, c, d, Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨hgap, rfl⟩))))), h⟩

private theorem col₃ {a b c d : ℕ} (hgap : d < c) (h : Candidate (a - 1) (b - 1) (c - 1) d) :
    HasCandidateMove a b c d :=
  ⟨a - 1, b - 1, c - 1, d, Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨hgap, rfl⟩)))))), h⟩

private theorem col₄ {a b c d : ℕ} (hd : 0 < d) (h : Candidate (a - 1) (b - 1) (c - 1) (d - 1)) :
    HasCandidateMove a b c d :=
  ⟨a - 1, b - 1, c - 1, d - 1, Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (⟨hd, rfl⟩))))))), h⟩

private theorem candidate_two {a b : ℕ} (hb : 0 < b) (ha : a % 2 = 0) :
    Candidate a b 0 0 :=
  Or.inr (Or.inl ⟨hb, rfl, ha⟩)

private theorem candidate_three {a b c : ℕ} (hc : 0 < c) (ha : 1 < a)
    (hao : a % 2 = 1) (hbo : b % 2 = 1) (hlast : 1 < c ∨ b = 1) :
    Candidate a b c 0 :=
  Or.inr (Or.inr (Or.inl ⟨hc, rfl, ha, hao, hbo, hlast⟩))

private theorem candidate_four {a b c d : ℕ} (hd : 0 < d) (h : Four a b c d) :
    Candidate a b c d :=
  Or.inr (Or.inr (Or.inr ⟨hd, h⟩))

private theorem move_at_most_two {a b : ℕ} (hba : b ≤ a) (hcand : ¬ Candidate a b 0 0) :
    HasCandidateMove a b 0 0 := by
  have ha : 0 < a := by
    by_contra hn
    exact hcand (Or.inl (by omega))
  by_cases hb : b = 0
  · subst b
    exact row₁ ha (Or.inl rfl)
  have hao : a % 2 = 1 := by
    by_contra hn
    exact hcand (candidate_two (by omega) (by omega))
  by_cases ha1 : a = 1
  · exact col₂ (by omega) (Or.inl (by omega))
  by_cases hab : b < a
  · exact col₁ hab (candidate_two (by omega) (by omega))
  · exact col₂ (by omega) (candidate_two (by omega) (by omega))

private theorem move_three {a b c : ℕ} (hba : b ≤ a) (hcb : c ≤ b) (hc : 0 < c)
    (hcand : ¬ Candidate a b c 0) : HasCandidateMove a b c 0 := by
  by_cases ha : a % 2 = 0
  · exact row₂ (by omega) (candidate_two hc ha)
  by_cases hb : b % 2 = 0
  · exact row₁ (by omega) (candidate_two hc hb)
  by_cases ha1 : a = 1
  · exact col₃ hc (Or.inl (by omega))
  have hlast : ¬ (1 < c ∨ b = 1) := fun hh =>
    hcand (candidate_three hc (by omega) (by omega) (by omega) hh)
  have hc1 : c = 1 := by omega
  subst c
  exact col₃ (by omega) (candidate_two (by omega) (by omega))

private theorem move_four_even {a b c d : ℕ} (hba : b ≤ a) (hcb : c ≤ b)
    (hdc : d ≤ c) (hd : 0 < d) (ha : a % 2 = 0) (hcand : ¬ Candidate a b c d) :
    HasCandidateMove a b c d := by
  by_cases hdd : 1 < d
  · have hpar : b % 2 = 1 ∧ c % 2 = 1 := by
      by_contra hn
      exact hcand (candidate_four hd ⟨ha, Or.inl ⟨by omega, hn⟩⟩)
    exact row₁ (by omega) (candidate_three hd (by omega) hpar.1 hpar.2 (Or.inl hdd))
  have hd1 : d = 1 := by omega
  subst d
  by_cases hc : c = 1
  · have hlast : ¬ (b = 1 ∨ b % 2 = 0) := fun hh =>
      hcand (candidate_four (by omega) ⟨ha, Or.inr (Or.inl ⟨rfl, hc, hh⟩)⟩)
    exact row₁ (by omega) (candidate_three (by omega) (by omega) (by omega) (by omega)
      (Or.inr hc))
  have hbo : b % 2 = 0 := by
    by_contra hb
    apply hcand
    refine candidate_four (by omega) ⟨ha, ?_⟩
    by_cases hc2 : c = 2
    · exact Or.inr (Or.inr (Or.inl ⟨rfl, hc2, Or.inl (by omega)⟩))
    · exact Or.inr (Or.inr (Or.inr ⟨rfl, by omega, by omega⟩))
  have hlast : 1 < c - 1 ∨ b - 1 = 1 := by
    by_contra hn
    exact hcand (candidate_four (by omega)
      ⟨ha, Or.inr (Or.inr (Or.inl ⟨rfl, by omega, Or.inl (by omega)⟩))⟩)
  have ha2 : 2 < a := by
    by_contra hn
    exact hcand (candidate_four (by omega)
      ⟨ha, Or.inr (Or.inr (Or.inl ⟨rfl, by omega, Or.inr (by omega)⟩))⟩)
  exact col₄ (by omega) (candidate_three (by omega) (by omega) (by omega) (by omega) hlast)

private theorem move_four_odd {a b c d : ℕ} (hba : b ≤ a) (hcb : c ≤ b)
    (hdc : d ≤ c) (hd : 0 < d) (ha : a % 2 = 1) : HasCandidateMove a b c d := by
  by_cases ha1 : a = 1
  · exact col₄ hd (Or.inl (by omega))
  by_cases hc : c = 1
  · have hd1 : d = 1 := by omega
    by_cases hb : b = 1
    · exact col₁ (by omega)
        (candidate_four hd ⟨by omega, Or.inr (Or.inl ⟨hd1, hc, Or.inl hb⟩)⟩)
    · exact row₂ (by omega) (candidate_three hd (by omega) ha (by omega) (Or.inr hc))
  by_cases hb : b % 2 = 1
  · exact row₄ hd (candidate_three (by omega) (by omega) ha hb (Or.inl (by omega)))
  by_cases hdd : 1 < d
  · by_cases hcodd : c % 2 = 1
    · exact row₂ (by omega) (candidate_three hd (by omega) ha hcodd (Or.inl hdd))
    · exact col₁ (by omega) (candidate_four hd ⟨by omega, Or.inl ⟨hdd, by omega⟩⟩)
  have hd1 : d = 1 := by omega
  by_cases hcodd : c % 2 = 1
  · exact col₂ (by omega) (candidate_four hd
      ⟨by omega, Or.inr (Or.inr (Or.inr ⟨hd1, by omega, by omega⟩))⟩)
  by_cases hc2 : c = 2
  · by_cases hb2 : b = 2
    · exact col₃ (by omega) (candidate_four hd
        ⟨by omega, Or.inr (Or.inl ⟨hd1, by omega, Or.inl (by omega)⟩)⟩)
    · exact col₁ (by omega) (candidate_four hd
        ⟨by omega, Or.inr (Or.inr (Or.inl ⟨hd1, hc2, Or.inl (by omega)⟩))⟩)
  · exact col₃ (by omega) (candidate_four hd
      ⟨by omega, Or.inr (Or.inr (Or.inr ⟨hd1, by omega, by omega⟩))⟩)

/-- The winning moves from Ma and Zhang’s manuscript, grouped by row count. -/
private theorem has_candidate_move {a b c d : ℕ}
    (hba : b ≤ a) (hcb : c ≤ b) (hdc : d ≤ c) (hcand : ¬ Candidate a b c d) :
    HasCandidateMove a b c d := by
  by_cases hd : d = 0
  · subst d
    by_cases hc : c = 0
    · subst c
      exact move_at_most_two hba hcand
    · exact move_three hba hcb (by omega) hcand
  · by_cases ha : a % 2 = 0
    · exact move_four_even hba hcb hdc (by omega) ha hcand
    · exact move_four_odd hba hcb hdc (by omega) (by omega)

private theorem aux_iff (fuel a b c d : ℕ) (hba : b ≤ a) (hcb : c ≤ b) (hdc : d ≤ c)
    (hsum : a + b + c + d ≤ fuel) :
    crimLosingAux fuel (p4 a b c d) ↔ Candidate a b c d := by
  induction fuel generalizing a b c d with
  | zero =>
    exact iff_of_true trivial (Or.inl (by omega))
  | succ fuel ih =>
    rw [crimLosingAux]
    constructor
    · intro hl
      by_contra hn
      obtain ⟨e, f, g, h, hm, hp⟩ := has_candidate_move hba hcb hdc hn
      obtain ⟨hf, hg, hh, hlt⟩ := next_bounds hba hcb hdc hm
      have hmem := (followers a b c d (p4 e f g h) hba hcb hdc).mpr ⟨e, f, g, h, hm, rfl⟩
      exact (hl _ hmem) ((ih e f g h hf hg hh (by omega)).mpr hp)
    · intro hp q hq
      obtain ⟨e, f, g, h, hm, rfl⟩ := (followers a b c d q hba hcb hdc).mp hq
      obtain ⟨hf, hg, hh, hlt⟩ := next_bounds hba hcb hdc hm
      exact fun hl => no_candidate_move hba hcb hdc hp hm ((ih e f g h hf hg hh (by omega)).mp hl)

private theorem losing_iff (a b c d : ℕ) (hba : b ≤ a) (hcb : c ≤ b) (hdc : d ≤ c) :
    crimLosing (p4 a b c d) ↔ Candidate a b c d := by
  rw [crimLosing, sum_p4]
  exact aux_iff _ _ _ _ _ hba hcb hdc le_rfl

theorem four_part (a b c d : ℕ) (hd : 1 ≤ d) (hdc : d ≤ c)
    (hcb : c ≤ b) (hba : b ≤ a) :
    crimLosing [a, b, c, d] ↔
      Even a ∧
        ((2 ≤ d ∧ ¬ (Odd b ∧ Odd c)) ∨
         (d = 1 ∧ c = 1 ∧ (b = 1 ∨ Even b)) ∨
         (d = 1 ∧ c = 2 ∧ (3 ≤ b ∨ a = 2)) ∨
         (d = 1 ∧ 3 ≤ c ∧ Odd b)) := by
  have hp : p4 a b c d = [a, b, c, d] := by
    simp [p4, show a ≠ 0 by omega, show b ≠ 0 by omega,
      show c ≠ 0 by omega, show d ≠ 0 by omega]
  rw [← hp, losing_iff a b c d hba hcb hdc]
  simp [Candidate, Four, show a ≠ 0 by omega, show c ≠ 0 by omega,
    show d ≠ 0 by omega, show 0 < d by omega, Nat.even_iff, Nat.odd_iff]

end CrimBridge
