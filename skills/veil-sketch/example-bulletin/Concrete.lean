import VeilRefinement.Frontend

veil module Bulletin

type reader
enum colour = {blank, red, blue}

individual board : colour
function seen : reader → colour

#gen_state

after_init {
  board := blank
  seen R := blank
}

action Post (who : reader) (c : colour) {
  require board = blank
  require c ≠ blank
  board := c
  seen who := c
}

action ReadBoard (who : reader) {
  seen who := board
}

safety [agreement] seen P ≠ blank → seen Q ≠ blank → seen P = seen Q

-- INVEIL_INVARIANTS
#gen_spec
-- INVEIL_CHECK
end Bulletin
