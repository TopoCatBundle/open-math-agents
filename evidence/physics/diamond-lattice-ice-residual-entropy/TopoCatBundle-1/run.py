# SPDX-License-Identifier: Apache-2.0
# Adapted from remuonageru, lefttosolve2/open-math-agents #400918,
# commit 8c82ea071c755cfe4cfce637414569108e052594.
# Changes by TopoCatBundle: enlarged graph, two conditioned paths,
# mixed-precision sweeps with reusable cuts, and a new error calculation.
"""Lower certificate for the orientation constant of cubic ice."""

from fractions import Fraction
from itertools import product
import json
from math import isqrt

import numpy as np


# Each row is (k, a, b, mask). Mask zero denotes the B site.
# The order below is for evaluating a contraction, not for inserting stars.
WITNESS = [
    (-5, -1,  2,  0), (-5, -1,  2,  9), (-5, -1,  1, 11), (-5, -1,  0,  3),
    (-6,  0,  1, 15), (-5,  0,  1,  0), (-5,  1, -2,  3), (-6,  0,  2,  0),
    (-5, -1,  1,  0), (-6, -1,  1,  7), (-6,  0,  1,  0), (-6, -1,  2, 13),
    (-5,  0,  0,  0), (-5,  1, -1,  0), (-6,  0,  0,  7), (-6,  1,  0,  0),
    (-6,  1, -1,  7), (-5,  0,  0, 15), (-5,  0, -1,  3), (-6, -1,  2,  0),
    (-5,  0,  2,  0), (-5,  2, -2,  0), (-6,  0,  2, 13), (-6,  3, -2,  0),
    (-6,  2, -2,  7), (-6,  2, -1,  0), (-5,  1, -1, 15), (-6,  1,  1,  0),
    (-5,  1,  0,  0), (-5,  0,  1, 15), (-6,  1,  0, 15), (-6,  2,  0,  0),
    (-5,  2, -1,  0), (-5,  2, -2, 15), (-6,  2, -1, 15), (-6,  1,  2,  0),
    (-6,  1,  1, 15), (-5,  1,  1,  0), (-6,  3, -1,  0), (-5,  1,  0, 15),
    (-6,  3, -2, 15), (-5,  3, -2,  0), (-5,  3, -3,  3), (-6,  2,  1,  0),
    (-6,  2,  0, 15), (-5,  2,  0,  0), (-5,  4, -3,  0), (-6,  4, -2,  0),
    (-5,  2, -1, 15), (-6,  4, -3,  3), (-6,  5, -3,  0), (-6,  5, -3, 10),
    (-6,  5, -2,  0), (-6,  4, -2, 15), (-5,  4, -3, 11), (-5,  4, -2,  0),
    (-5,  3, -2, 15), (-5,  3, -1,  0), (-6,  3, -1, 15), (-6,  4, -1,  0),
    (-6,  3,  0,  0), (-5,  5, -3,  0), (-5,  5, -3, 10), (-5,  5, -2,  0),
    (-6,  5, -2, 15), (-6,  6, -2,  0), (-5,  4, -2, 15), (-6,  6, -2, 10),
    (-5,  5, -2, 10), (-6,  6, -1,  0), (-6,  5, -1,  0), (-6,  5, -1, 15),
    (-6,  4, -1, 15), (-5,  5, -1,  0), (-5,  4, -1,  0), (-5,  4, -1, 15),
    (-5,  3, -1, 15), (-5,  0,  2, 13), (-6,  1,  2, 13), (-5,  1,  2,  0),
    (-5,  1,  1, 15), (-6,  4,  0,  0), (-6,  3,  0, 15), (-5,  3,  0,  0),
    (-5,  2,  0, 15), (-5,  2,  1,  0), (-6,  2,  1, 15), (-6,  3,  1,  0),
    (-6,  2,  2,  0), (-6,  5,  0,  0), (-6,  4,  0, 15), (-5,  4,  0,  0),
    (-5,  3,  0, 15), (-6,  5,  0, 14), (-6,  5,  1,  0), (-6,  4,  1,  0),
    (-6,  3,  1, 15), (-6,  4,  1, 15), (-6,  4,  2,  0), (-6,  3,  2,  0),
    (-6,  3,  2, 13), (-6,  2,  2, 13), (-5,  3,  1,  0), (-5,  2,  1, 15),
    (-5,  2,  2,  0), (-5,  1,  2, 13), (-5,  2,  2, 13), (-5,  3,  2,  0),
    (-5,  3,  1, 15), (-5,  3,  2,  9), (-5,  4,  2,  0), (-5,  4,  1,  0),
    (-5,  4,  1, 11), (-5,  4,  0, 15), (-5,  5,  1,  0), (-5,  5,  0,  0),
    (-5,  5,  0, 11), (-5,  6,  0,  0), (-5,  6, -1, 10), (-5,  5, -1, 15),
    (-5,  6, -1,  0), (-4,  2,  2,  0), (-4,  1,  2,  0), (-4,  0,  2,  0),
    (-4,  1,  1,  0), (-4,  0,  1, 15), (-4,  1,  1, 15), (-4,  0,  1,  0),
    (-4,  2,  1,  0), (-4,  2,  1, 15), (-4,  3,  1,  0), (-4, -1,  1, 13),
    (-4, -1,  1,  0), (-4,  0,  0,  0), (-4,  0,  0, 15), (-4, -1,  0, 15),
    (-4, -1,  0,  0), (-4, -1, -1,  3), (-4,  1,  0,  0), (-4,  0, -1,  0),
    (-4,  0, -1, 15), (-4,  1,  0, 15), (-4,  1, -1,  0), (-4,  2,  0,  0),
    (-4,  2,  0, 15), (-4,  1, -1, 15), (-4,  3,  0,  0), (-4,  2, -1,  0),
    (-4,  2, -1, 15), (-4,  3, -1,  0), (-4,  3, -1, 15), (-4,  3,  0, 15),
    (-4,  4, -1,  0), (-4,  4,  0,  0), (-4,  4, -1, 15), (-4,  5, -1,  0),
    (-4,  5, -1, 14), (-4,  5,  0,  0), (-4,  4,  0, 15), (-4,  4,  1,  0),
    (-4,  3,  1, 13), (-4,  5, -2, 10), (-4,  1, -2,  7), (-4,  2, -2,  0),
    (-4,  2, -2, 15), (-4,  3, -2,  0), (-4,  3, -2, 15), (-4,  4, -2,  0),
    (-4,  4, -2, 15), (-4,  5, -2,  0), (-4,  5, -3, 10), (-4,  5, -3,  0),
    (-4,  4, -3, 15), (-4,  4, -3,  0), (-4,  3, -3, 15), (-4,  3, -3,  0),
    (-4,  2, -3,  7), (-3, -2,  1,  0), (-3, -2,  1,  9), (-3, -2,  0,  3),
    (-3, -1,  1,  0), (-3, -1,  0,  0), (-3, -1,  0, 15), (-3,  0,  0,  0),
    (-3, -1, -1,  7), (-3,  0, -1,  0), (-3,  0, -2,  7), (-3,  1, -2,  0),
    (-3,  1, -3,  3), (-3,  2, -3,  0), (-3,  0, -1, 15), (-3,  1, -1,  0),
    (-3,  1, -2, 15), (-3,  2, -2,  0), (-3,  2, -3, 15), (-3,  3, -3,  0),
    (-3, -1,  1, 13), (-3,  0,  1,  0), (-3,  0,  0, 15), (-3,  1,  0,  0),
    (-3,  1, -1, 15), (-3,  2, -1,  0), (-3,  2, -2, 15), (-3,  3, -2,  0),
    (-3,  3, -3, 15), (-3,  4, -3,  0), (-2, -1,  1,  0), (-3,  0,  1, 13),
    (-3,  1,  1,  0), (-3,  1,  0, 15), (-3,  2,  0,  0), (-3,  2, -1, 15),
    (-3,  3, -1,  0), (-3,  3, -2, 15), (-3,  4, -2,  0), (-3,  4, -3, 15),
    (-3,  5, -3,  0), (-3,  5, -3, 10), (-3,  5, -2,  0), (-3,  4, -2, 15),
    (-3,  4, -1,  0), (-3,  3, -1, 15), (-3,  3,  0,  0), (-3,  2,  0, 15),
    (-3,  2,  1,  0), (-3,  1,  1, 13), (-3,  5, -2, 10), (-3,  2,  1, 13),
    (-3,  3,  1,  0), (-3,  3,  0, 15), (-3,  4,  0,  0), (-3,  4, -1, 15),
    (-3,  5, -1,  0), (-2,  2,  1,  0), (-2,  1,  1,  0), (-2,  0,  1,  0),
    (-3,  3,  1, 13), (-3,  4,  1,  0), (-2,  3,  1,  0), (-3,  4,  0, 15),
    (-3,  5, -1, 14), (-3,  5,  0,  0), (-3,  5,  0, 12), (-2,  5,  0,  0),
    (-2,  5, -1, 10), (-2,  5, -1,  0), (-2,  4,  0,  9), (-2,  4,  0,  0),
    (-2,  4, -1, 15), (-2,  3,  0, 15), (-2,  3,  0,  0), (-2,  2,  0, 15),
    (-2,  4, -1,  0), (-2,  2,  0,  0), (-2,  3, -1, 15), (-2,  1,  0, 15),
    (-2,  3, -1,  0), (-2,  1,  0,  0), (-2,  2, -1, 15), (-2,  0,  0, 15),
    (-2,  2, -1,  0), (-2,  0,  0,  0), (-2, -1,  0, 15), (-2,  1, -1, 15),
    (-2,  1, -1,  0), (-2, -1,  0,  0), (-2,  0, -1, 15), (-2,  0, -1,  0),
    (-2, -1, -1, 15), (-2, -1, -1,  0), (-2, -2, -1,  7), (-2, -2,  0,  0),
    (-2, -2,  0, 13), (-2, -1, -2,  7), (-2,  0, -2,  0), (-2,  0, -2, 15),
    (-2,  1, -2,  0), (-2,  1, -2, 15), (-2,  2, -2,  0), (-2,  2, -2, 15),
    (-2,  3, -2,  0), (-2,  3, -2, 15), (-2,  4, -2,  0), (-2,  4, -2, 15),
    (-2,  5, -2,  0), (-2,  5, -3, 10), (-2,  5, -3,  0), (-2,  4, -3, 15),
    (-2,  4, -3,  0), (-2,  3, -3, 15), (-2,  3, -3,  0), (-2,  2, -3, 15),
    (-2,  2, -3,  0), (-2,  1, -3, 15), (-2,  0, -3,  7), (-2,  1, -3,  0),
    (-2,  1, -4,  7), (-2,  2, -4,  0), (-2,  2, -4, 15), (-2,  3, -4,  0),
    (-2,  3, -4, 14), (-1,  1, -4,  0), (-1,  0, -4,  3), (-1,  0, -3,  0),
    (-1, -1, -3,  3), (-1, -1, -2,  0), (-1, -2, -2,  3), (-1, -2, -1,  0),
    (-1,  2, -4,  0), (-1,  1, -4, 15), (-1,  1, -3,  0), (-1,  0, -3, 15),
    (-1,  0, -2,  0), (-1, -1, -2, 15), (-1, -1, -1,  0), (-1, -2, -1, 15),
    (-1, -2,  0,  0), (-1,  3, -4,  0), (-1,  2, -4, 15), (-1,  2, -3,  0),
    (-1,  1, -3, 15), (-1,  1, -2,  0), (-1,  0, -2, 15), (-1,  0, -1,  0),
    (-1, -1, -1, 15), (-1, -1,  0,  0), (-1, -2,  0, 13), (-1, -1,  0, 13),
    (-1,  0,  0,  0), (-1,  0, -1, 15), (-1,  1, -1,  0), (-1,  1, -2, 15),
    (-1,  2, -2,  0), (-1,  2, -3, 15), (-1,  3, -3,  0), (-1,  3, -4, 15),
    (-1,  4, -4,  0), (-1,  4, -4, 10), (-1,  4, -3,  0), (-1,  3, -3, 15),
    (-1,  3, -2,  0), (-1,  2, -2, 15), (-1,  2, -1,  0), (-1,  1, -1, 15),
    (-1,  1,  0,  0), (-1,  0,  0, 13), (-1,  1,  0, 13), (-1,  2,  0,  0),
    (-1,  2, -1, 15), (-1,  3, -1,  0), (-1,  3, -2, 15), (-1,  4, -2,  0),
    (-1,  4, -3, 15), (-1,  5, -3,  0), (-1,  5, -3, 10), (-1,  5, -2,  0),
    (-1,  4, -2, 15), (-1,  4, -1,  0), (-1,  3, -1, 15), (-1,  3,  0,  0),
    (-1,  2,  0, 13), (-1,  4, -1, 10), (-1,  4,  0,  0), (-1,  3,  0,  9),
    ( 0,  2,  0,  0), ( 0,  1, -4,  0), ( 0,  0, -4, 11), ( 0,  0, -4,  0),
    ( 0, -1, -4,  3), ( 0, -1, -3,  0), ( 0, -2, -3,  3), ( 0, -2, -2,  0),
    ( 0,  0, -3,  0), ( 0, -1, -3, 15), ( 0, -1, -2,  0), ( 0, -2, -2, 11),
    ( 0, -2, -1,  0), ( 0, -3, -1,  3), ( 0, -3,  0,  0), ( 0, -3,  0,  9),
    ( 0, -2,  0,  0), ( 0, -2, -1, 15), ( 0, -1, -1,  0), ( 0, -1, -2, 15),
    ( 0,  0, -2,  0), ( 0,  0, -3, 15), ( 0,  1, -3,  0), ( 0,  1, -4, 15),
    ( 0,  2, -4,  0), ( 0, -2,  0, 13), ( 0, -1,  0,  0), ( 0, -1, -1, 15),
    ( 0,  0, -1,  0), ( 0,  0, -2, 15), ( 0,  1, -2,  0), ( 0,  1, -3, 15),
    ( 0,  2, -3,  0), ( 0,  2, -4, 15), ( 0,  3, -4,  0), ( 0, -1,  0, 13),
    ( 0,  0,  0,  0), ( 0,  0,  0, 13), ( 0,  1,  0,  0), ( 0,  0, -1, 15),
    ( 0,  1, -1,  0), ( 0,  1, -1, 15), ( 0,  1, -2, 15), ( 0,  2, -1,  0),
    ( 0,  2, -2,  0), ( 0,  2, -1, 15), ( 0,  2, -2, 15), ( 0,  3, -1,  0),
    ( 0,  3, -2,  0), ( 0,  3, -2, 15), ( 0,  2, -3, 15), ( 0,  3, -3,  0),
    ( 0,  3, -3, 15), ( 0,  4, -3,  0), ( 0,  4, -2,  0), ( 0,  4, -3, 14),
    ( 0,  4, -2, 14), ( 0,  4, -1,  0), ( 0,  3, -1, 13), ( 0,  3, -4, 15),
    ( 0,  4, -4,  0), ( 0,  4, -4, 14), ( 1, -1,  0,  0), ( 1, -2,  0,  0),
    ( 1,  0,  0,  0), ( 1, -1, -1,  0), ( 1, -1, -1, 15), ( 1, -2, -1, 15),
    ( 1,  0, -1,  0), ( 1, -2, -1,  0), ( 1,  0, -1, 15), ( 1, -3, -1,  9),
    ( 1,  1, -1,  0), ( 1, -3, -1,  0), ( 1, -3, -2,  3), ( 1, -2, -2,  0),
    ( 1, -2, -2, 15), ( 1, -1, -2,  0), ( 1, -1, -2, 15), ( 1,  0, -2,  0),
    ( 1,  0, -2, 15), ( 1, -2, -3,  3), ( 1, -1, -3,  0), ( 1,  1, -2,  0),
    ( 1, -1, -3, 15), ( 1,  0, -3,  0), ( 1,  0, -3, 15), ( 1, -1, -4,  3),
    ( 1,  1, -3,  0), ( 1,  1, -3, 15), ( 1,  2, -3,  0), ( 1,  1, -2, 15),
    ( 1,  2, -2,  0), ( 1,  2, -3, 15), ( 1,  3, -3,  0), ( 1,  0, -4,  0),
    ( 1,  0, -4, 15), ( 1,  1, -4,  0), ( 1,  1, -4, 15), ( 1,  2, -4,  0),
    ( 1,  2, -4, 15), ( 1,  3, -4,  0), ( 1,  3, -4, 15), ( 1,  4, -4,  0),
    ( 1,  1, -5,  7), ( 1,  2, -5,  0), ( 1,  2, -5, 15), ( 1,  3, -5,  0),
    ( 1,  3, -5, 14), ( 1,  4, -4, 14), ( 1,  4, -3,  0), ( 1,  3, -3, 15),
    ( 1,  3, -2,  0), ( 1,  2, -2, 15), ( 1,  2, -1,  0), ( 1,  1, -1, 13),
    ( 1,  4, -3, 10), ( 1,  4, -2,  0), ( 1,  3, -2, 15), ( 1,  3, -1,  0),
    ( 1,  2, -1, 13), ( 1,  4, -2, 10), ( 1,  3, -1,  9), ( 1,  4, -1,  0),
    ( 2, -3, -2,  0), ( 2, -3, -3,  3), ( 2, -3, -2, 11), ( 2, -2, -2,  0),
    ( 2, -3, -1,  0), ( 2, -3, -1,  9), ( 2, -2, -1,  0), ( 2, -2, -3,  0),
    ( 2, -2, -3, 15), ( 2, -2, -4,  3), ( 2, -1, -4,  0), ( 2, -1, -3,  0),
    ( 2, -1, -4, 15), ( 2,  0, -4,  0), ( 2,  0, -5,  3), ( 2,  1, -5,  0),
    ( 2, -2, -2, 15), ( 2, -1, -2,  0), ( 2, -1, -3, 15), ( 2,  0, -3,  0),
    ( 2,  0, -4, 15), ( 2,  1, -4,  0), ( 2,  1, -5, 15), ( 2,  2, -5,  0),
    ( 2,  3, -5,  0), ( 2,  2, -5, 15), ( 2,  2, -4,  0), ( 2,  1, -4, 15),
    ( 2,  1, -3,  0), ( 2,  0, -3, 15), ( 2,  0, -2,  0), ( 2, -1, -2, 15),
    ( 2, -1, -1,  0), ( 2, -2, -1, 13), ( 2,  3, -5, 14), ( 2,  3, -4,  0),
    ( 2,  2, -4, 15), ( 2,  2, -3,  0), ( 2,  1, -3, 15), ( 2,  1, -2,  0),
    ( 2,  0, -2, 15), ( 2,  0, -1,  0), ( 2, -1, -1, 13), ( 2,  4, -4,  0),
    ( 2,  3, -4, 15), ( 2,  3, -3,  0), ( 2,  2, -3, 15), ( 2,  2, -2,  0),
    ( 2,  1, -2, 15), ( 2,  1, -1,  0), ( 2,  0, -1, 13), ( 2,  4, -4, 10),
    ( 2,  1, -1, 13), ( 2,  2, -1,  0), ( 2,  2, -2, 15), ( 2,  3, -2,  0),
    ( 2,  3, -3, 15), ( 2,  4, -3,  0), ( 2,  4, -3, 14), ( 2,  4, -2,  0),
    ( 2,  3, -2, 15), ( 2,  3, -1,  0), ( 2,  2, -1, 13), ( 3,  2, -1,  0),
    ( 3,  4, -3,  0), ( 3,  3, -2,  0), ( 3,  2, -2, 11), ( 3,  3, -3, 11),
    ( 3,  1, -1,  0), ( 3, -2, -1,  0), ( 3,  2, -2,  0), ( 3,  0, -1,  0),
    ( 3,  3, -3,  0), ( 3,  2, -3, 15), ( 3,  2, -3,  0), ( 3,  1, -2, 15),
    ( 3,  1, -2,  0), ( 3, -1, -1,  0), ( 3,  0, -2, 15), ( 3,  0, -2,  0),
    ( 3,  1, -3, 15), ( 3,  1, -3,  0), ( 3,  0, -3, 15), ( 3, -1, -2, 15),
    ( 3,  0, -3,  0), ( 3, -1, -2,  0), ( 3, -1, -3, 15), ( 3, -1, -3,  0),
    ( 3, -2, -2, 15), ( 3, -2, -2,  0), ( 3, -2, -3, 15), ( 3, -2, -3,  0),
    ( 3,  3, -4, 14), ( 3,  3, -4,  0), ( 3,  2, -4, 15), ( 3,  2, -4,  0),
    ( 3,  1, -4, 15), ( 3,  1, -4,  0), ( 3,  0, -4, 15), ( 3,  0, -4,  0),
    ( 3, -1, -4, 15), ( 3, -1, -4,  0), ( 3, -2, -4,  7), ( 3,  3, -5,  0),
    ( 3,  3, -5, 14), ( 3,  2, -5, 15), ( 3,  2, -5,  0), ( 3,  1, -5, 15),
    ( 3,  1, -5,  0), ( 3,  0, -5, 15), ( 3,  0, -5,  0), ( 3, -1, -5,  7),
    ( 3,  1, -6,  7), ( 3,  2, -6,  0), ( 3,  2, -6, 14), ( 4, -1, -5,  0),
    ( 4, -2, -5,  3), ( 4, -2, -4,  0), ( 4, -3, -4,  3), ( 4, -3, -3,  0),
    ( 3, -3, -3,  7), ( 3, -3, -2,  0), ( 3, -3, -2, 13), ( 4,  1, -6,  0),
    ( 4,  0, -6,  3), ( 4,  0, -5,  0), ( 4, -1, -5, 15), ( 4, -1, -4,  0),
    ( 4, -2, -4, 15), ( 4, -2, -3,  0), ( 4, -3, -3, 15), ( 4, -3, -2,  0),
    ( 4, -3, -2, 13), ( 4, -2, -2,  0), ( 4, -2, -3, 15), ( 4, -1, -3,  0),
    ( 4, -1, -4, 15), ( 4,  0, -4,  0), ( 4,  0, -5, 15), ( 4,  1, -5,  0),
    ( 4,  1, -6, 15), ( 4,  2, -6,  0), ( 5, -3, -2,  0), ( 5, -3, -3, 11),
    ( 5, -3, -3,  0), ( 5, -2, -3,  0), ( 4,  2, -6, 14), ( 4,  2, -5,  0),
    ( 4,  1, -5, 15), ( 4,  1, -4,  0), ( 4,  0, -4, 15), ( 4,  0, -3,  0),
    ( 4, -1, -3, 15), ( 4, -1, -2,  0), ( 4, -2, -2, 13), ( 5, -3, -4,  3),
    ( 5, -2, -4,  0), ( 5, -2, -4, 15), ( 5, -1, -4,  0), ( 5, -2, -5,  3),
    ( 5, -1, -5,  0), ( 5, -1, -5, 15), ( 5,  0, -5,  0), ( 5, -1, -6,  3),
    ( 5,  0, -6,  0), ( 5,  0, -6, 15), ( 5,  1, -6,  0), ( 5, -2, -2,  0),
    ( 5, -2, -3, 15), ( 5, -1, -3,  0), ( 5, -1, -4, 15), ( 5,  0, -4,  0),
    ( 5,  0, -5, 15), ( 5,  1, -5,  0), ( 5,  1, -6, 15), ( 5,  2, -6,  0),
    ( 4, -1, -2, 13), ( 4,  0, -2,  0), ( 4,  0, -3, 15), ( 4,  1, -3,  0),
    ( 4,  1, -4, 15), ( 4,  2, -4,  0), ( 4,  2, -5, 15), ( 4,  3, -5,  0),
    ( 5, -1, -2,  0), ( 5, -1, -3, 15), ( 4,  0, -2, 13), ( 4,  1, -2,  0),
    ( 4,  1, -3, 15), ( 4,  2, -3,  0), ( 4,  2, -4, 15), ( 4,  3, -4,  0),
    ( 4,  3, -5, 14), ( 5,  0, -3,  0), ( 5,  0, -4, 15), ( 5,  1, -4,  0),
    ( 5,  1, -5, 15), ( 5,  2, -5,  0), ( 5,  2, -6, 14), ( 5,  0, -2,  0),
    ( 5,  0, -3, 15), ( 5,  1, -3,  0), ( 5,  1, -4, 15), ( 5,  2, -4,  0),
    ( 5,  2, -5, 15), ( 5,  3, -5,  0), ( 4,  3, -4, 14), ( 5,  3, -5, 14),
    ( 5,  3, -4,  0), ( 5,  2, -4, 15), ( 4,  3, -3,  0), ( 4,  2, -3, 15),
    ( 5,  2, -3,  0), ( 5,  1, -3, 15), ( 5,  1, -2,  0), ( 4,  1, -2, 13),
    ( 4,  2, -2,  0), ( 5,  3, -4, 10), ( 4,  3, -3, 14), ( 5,  3, -3,  0),
    ( 4,  3, -2,  0), ( 4,  2, -2, 13), ( 5,  2, -2,  0), ( 5,  2, -3, 15),
    ( 6,  3, -5,  0), ( 6,  2, -3,  0), ( 6,  2, -4, 10), ( 6,  2, -4,  0),
    ( 6,  2, -5, 11), ( 6,  1, -3,  9), ( 6,  1, -3,  0), ( 6,  1, -4, 11),
    ( 6,  1, -4,  0), ( 6,  1, -5, 11), ( 6,  2, -5,  0), ( 6,  1, -5,  0),
    ( 6,  2, -6, 10), ( 6,  2, -6,  0), ( 6, -1, -3,  9), ( 6,  1, -6, 11),
    ( 6,  0, -3,  0), ( 6,  0, -4, 11), ( 6,  0, -3,  9), ( 6,  0, -4,  0),
    ( 6,  0, -5, 11), ( 6,  0, -5,  0), ( 6,  1, -6,  0), ( 6, -1, -5,  0),
    ( 6, -2, -6,  3), ( 6,  0, -6, 11), ( 6, -1, -5, 11), ( 6, -1, -6,  0),
    ( 6, -1, -3,  0), ( 6,  0, -6,  0), ( 6, -1, -4, 11), ( 6, -2, -5,  0),
    ( 6, -1, -4,  0), ( 6, -2, -5, 11), ( 6, -3, -4,  0), ( 6, -4, -3,  0),
    ( 6, -2, -3,  9), ( 6,  0, -7,  3), ( 6,  1, -7, 10), ( 6, -1, -6, 11),
    ( 6, -3, -3,  9), ( 6, -3, -4, 11), ( 6, -2, -3,  0), ( 6, -2, -4, 11),
    ( 6, -4, -3,  9), ( 6,  1, -7,  0), ( 6, -3, -3,  0), ( 6, -4, -4,  3),
    ( 6, -2, -4,  0),
]

ORIGIN = (0, 0, 0, 1)
THIRD = 1.0 / 3.0


def witness():
    vertices = [(k, a, b, int(m != 0)) for k, a, b, m in WITNESS]
    edges = {v: set() for v in vertices}
    assert len(vertices) == len(edges)
    for v, (k, a, b, m) in zip(vertices, WITNESS):
        if m:
            assert 1 <= m < 16
            assert (2 * b + k, -k, a) <= (0, 0, 0)
            ends = [(k, a + 1, b), (k, a, b + 1), (k + 1, a, b), (k, a, b)]
            for j, x in enumerate(ends):
                if m & (1 << j):
                    u = x + (0,)
                    edges[v].add(u)
                    edges[u].add(v)
    assert len(edges[ORIGIN]) == 3
    assert all(2 <= len(nbrs) <= 4 for nbrs in edges.values())
    return vertices, edges


def cuts(order, graph):
    counts = [0]
    seen = set()
    for v in order:
        jump = len(graph[v]) - 2 * len(seen & graph[v])
        counts.append(counts[-1] + jump)
        seen.add(v)
    assert counts[-1] == 0
    return counts


def bits(n):
    return product((0, 1), repeat=n)


def groups(data, axes):
    # Keep a length-one last dimension, so these are always views.
    result = {}
    key = [slice(None)] * data.ndim
    for choice in bits(len(axes)):
        for j, bit in zip(axes, choice):
            key[j] = bit
        result.setdefault(sum(choice), []).append(data[tuple(key)])
    return result


def change_omission(data, axis, parity):
    # The selected axis will stand for the previously omitted bit.
    # Values are exchanged iff the other explicit bits have sum different from parity mod two.
    x, y = np.moveaxis(data, axis, 0)
    k = max(0, x.ndim - 21)
    d = x.ndim - 1 - k
    mask = np.empty(1 << d, dtype=np.bool_)
    mask[0] = False
    for j in range(d):
        h = 1 << j
        np.logical_not(mask[:h], out=mask[h:2 * h])
    odd = mask.reshape([2] * d + [1])
    even = np.logical_not(odd)
    for prefix in bits(k):
        use = even if (sum(prefix) + parity) % 2 else odd
        a, b = x[prefix], y[prefix]
        temp = a.copy()
        np.copyto(a, b, where=use)
        np.copyto(b, temp, where=use)


def join(left, right):
    # Match the two cuts, leaving the three bits of the origin free.
    q, x = left
    r, y = right
    L = groups(x, [i for i, (_, u) in enumerate(q) if u == ORIGIN])
    R = groups(y, [i for i, (_, u) in enumerate(r) if u == ORIGIN])
    e = [(a, b) for a, b in q if b != ORIGIN]
    f = [(a, b) for b, a in r if a != ORIGIN]
    assert sorted(e) == sorted(f)
    perm = [f.index(w) for w in e] + [len(e)]
    sums = [0.0, 0.0]
    pairs = [0, 0]
    for i, rows in L.items():
        for j, cols in R.items():
            if (i + j) % 2:
                continue
            index = (i + j) // 2
            for u in rows:
                for v in cols:
                    pairs[index] += 1
                    vt = v.transpose(perm)
                    for key in bits(max(0, u.ndim - 21)):
                        z = np.multiply(u[key], vt[key], dtype=np.float64)
                        sums[index] += float(z.sum())
    assert pairs == [1, 3]
    assert len(e) <= 27
    assert all(0 < t < 2.0**260 for t in sums)
    return Fraction(sums[0]), Fraction(sums[1])


# Each extra B site is joined to precisely the two listed A sites.
# Coordinates throughout are (k, a, b), with the fourth entry 1 for A.
BRIDGES = [
    ((0, 3, 0), (-1, 3, 0), (0, 3, -1)),
    ((1, -3, 0), (0, -3, 0), (1, -3, -1)),
]


def check_bridges(order, graph):
    seen = set(graph)
    ends = set()
    for b_site, left, right in BRIDGES:
        assert b_site + (0,) not in seen
        seen.add(b_site + (0,))
        for a in (left, right):
            v = a + (1,)
            assert v not in ends and len(graph[v]) < 4
            ends.add(v)
            delta = tuple(t - s for s, t in zip(a, b_site))
            assert delta in [(0, 0, 0), (1, 0, 0), (0, 1, 0), (0, 0, 1)]
        assert order.index(left + (1,)) < order.index(ORIGIN) < order.index(right + (1,))


def check_table(x):
    # Every positive value must be normal even in the narrower format.
    assert np.max(x) < 2.0**110
    if np.min(x) >= 2.0**-120:
        return
    assert np.min(x) >= 0
    for a in x.reshape(-1, min(x.size, 1 << 21)):
        assert not np.any((a > 0) & (a < 2.0**-120))


def update(data, axes, n, fixed, buffer):
    # Even at a wide cut, do the arithmetic in double precision.
    by_weight = groups(data, axes)
    width = data.ndim - 1 - len(axes) + n
    assert width <= 27
    dtype = np.float32 if width == 27 else np.float64
    out = buffer.view(dtype)[:1 << width].reshape([2] * width + [1])
    ready = {}
    for choice in bits(n):
        j = sum(choice) + fixed
        dest = out[choice]
        if j in ready:
            np.copyto(dest, ready[j])
            continue
        ready[j] = dest
        thirds = by_weight.get(2 - j, [])
        ones = by_weight.get(-j, []) + by_weight.get(4 - j, [])
        assert len(thirds) <= 6 and len(ones) <= 2
        if not thirds and not ones:
            dest.fill(0)
            continue
        k = max(0, dest.ndim - 20) if dtype == np.float32 else 0
        for p in bits(k):
            block = dest[p]
            tmp = np.empty(block.shape, np.float64) if dtype == np.float32 else block
            terms = thirds or ones
            if len(terms) > 1:
                np.add(terms[0][p], terms[1][p], out=tmp, dtype=np.float64)
                for z in terms[2:]:
                    np.add(tmp, z[p], out=tmp, dtype=np.float64)
            else:
                np.copyto(tmp, terms[0][p])
            if thirds:
                np.multiply(tmp, THIRD, out=tmp)
                for z in ones:
                    np.add(tmp, z[p], out=tmp, dtype=np.float64)
            if tmp is not block:
                check_table(tmp)
                np.copyto(block, tmp, casting="same_kind")
    return out


def checkpoint(data):
    check_table(data)
    x = data.astype(np.float32, copy=True)
    return x


def sweep(order, graph, common, buffers, start, stop, saved, extra):
    pos = {v: i for i, v in enumerate(order)}
    if saved is None:
        assert start == 0
        wires, omitted, data = [], None, np.ones(1)
    else:
        wires, omitted, data = saved
        wires = wires.copy()
        if omitted[1] == order[start]:
            data = data.copy()
    parity = 0
    for i in range(start, stop):
        v = order[i]
        if omitted is not None and omitted[1] == v:
            candidates = [j for j, e in enumerate(wires) if e[1] != v]
            j = max(candidates, key=lambda t: pos[wires[t][1]])
            change_omission(data, j, parity)
            wires[j], omitted = omitted, wires[j]
        incoming = [j for j, e in enumerate(wires) if e[1] == v]
        outgoing = [(v, u) for u in sorted(graph[v]) if pos[u] > i]
        wires = outgoing + [e for e in wires if e[1] != v]
        fixed = extra.get(v, 0)
        parity ^= fixed
        data = update(data, incoming, len(outgoing), fixed, buffers[i % 2])
        if omitted is None and len(wires) >= 10:
            assert parity == 0
            j = max(range(len(wires)), key=lambda t: pos[wires[t][1]])
            omitted = wires.pop(j)
            a, b = np.moveaxis(data, j, 0)
            assert not np.any((a != 0) & (b != 0))
            data = a + b
    if saved is None:
        assert not extra and omitted is not None
        return wires, omitted, checkpoint(data)
    assert parity == sum(extra.values()) % 2 and order[stop] == ORIGIN
    if omitted != common:
        j = wires.index(common)
        change_omission(data, j, parity)
        wires[j], omitted = omitted, wires[j]
    assert omitted == common
    return wires, data


def evaluate(order, graph):
    check_bridges(order, graph)
    assert max(cuts(order, graph)) == 28
    assert len(order) < 800
    root = order.index(ORIGIN)
    assert max(root, len(order) - root - 1) < 420
    cross = [(v, u) for v in order[:root] for u in graph[v] if order.index(u) > root]
    common = max(cross, key=lambda p: order.index(p[1]) - order.index(p[0]))
    rev = order[::-1]
    left = [l + (1,) for _, l, r in BRIDGES]
    right = [r + (1,) for _, l, r in BRIDGES]
    i = min(order.index(v) for v in left)
    j = min(rev.index(v) for v in right)
    buffers = np.empty((2, 1 << 26), dtype=np.float64)
    l0 = sweep(order, graph, common, buffers, 0, i, None, {})
    r0 = sweep(rev, graph, common[::-1], buffers, 0, j, None, {})
    a = b = Fraction(0)
    for flags in bits(len(BRIDGES)):
        q, x = sweep(order, graph, common, buffers, i, root, l0, dict(zip(left, flags)))
        lx = q, checkpoint(x)
        ry = sweep(rev, graph, common[::-1], buffers, j, rev.index(ORIGIN),
                   r0, dict(zip(right, flags)))
        check_table(ry[1])
        aa, bb = join(lx, ry)
        print("bridges, terms", flags, aa, bb, flush=True)
        a += aa / (3 ** sum(flags))
        b += bb / (3 ** sum(flags))
        del lx, ry
    return a, b


def lower():
    assert np.finfo(np.float64).nmant == 52 and np.finfo(np.float32).nmant == 23
    assert 3 * Fraction(THIRD) == 1 - Fraction(1, 2**54)
    order, graph = witness()
    a, b = evaluate(order, graph)
    wide = cuts(order, graph).count(28)
    eps = Fraction(wide + 3, 2**24) + Fraction(10 * len(order) + 2**21, 2**53)
    assert 0 < eps < 1
    square = Fraction(9, 4) * (1 + b * (1 - eps)**2 / (3 * a))
    scale = 10**12
    v = isqrt(square.numerator * scale**2 // square.denominator)
    print("wide cuts, error", wide, eps)
    return f"{v // scale}.{v % scale:012d}"


if __name__ == "__main__":
    print(json.dumps({"interval": [lower(), "1.50984"]}))
