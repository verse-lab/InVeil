import VeilRefinement.Frontend

veil module BulletinPair

enum reader = {i, j}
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

-- An outside reader can post the first colour or take a step invisible to the pair.
action env (nextColour : colour) {
  require board = blank ∨ nextColour = board
  board := nextColour
}

safety [agreement] seen i ≠ blank → seen j ≠ blank → seen i = seen j

-- INVEIL_INVARIANTS
#gen_spec
-- INVEIL_CHECK
end BulletinPair
