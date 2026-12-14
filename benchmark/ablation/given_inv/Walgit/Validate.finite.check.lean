-- Two replicas and two values. Segment and sequence keys retain Int.
set_option veil.violationIsError false in
#model_check {} {} (maxDepth := 14)
